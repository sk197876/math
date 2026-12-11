(** Blueprint new:countable_dense, supporting Allard 2.6(3), printed
    p. 426.  On a locally compact metric space X with a countable dense
    subset Q there are a countable subset D of K(X) and l_1, l_2, ... in D
    with 0 <= l_j <= 1 such that, for every f in K(X), some j and
    g_1, g_2, ... in D satisfy |f(x) - g_i(x)| <= i^-1 l_j(x) for x in X.
    The members of D are differences of maxima of finitely many multiples
    of the tents [x |-> inf {1, sup {0, 2 - |x - c| / r}}] with c in Q. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals ereal topology normedtype lra.
From Federer Require Import FunctionLatticeUP FunctionLatticeLaws
  CompactSupportFunctionUP CompactSupportFunctionLattice CompactFiniteCover
  CountableDefaultEnumeration RealMetricBackground.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Clamp.
Variable R : realType.

(** Source for [allard_clampE]: supporting the cases of the clamp
    [t |-> inf {1, sup {0, t}}]. *)
Lemma allard_clampE (t : R) :
  Order.min 1 (Order.max 0 t) = if t <= 0 then 0 else if t <= 1 then t else 1.
Proof.
case: (leP t 0)=> h0.
- by case: (leP 0 1)=> h; last by lra.
- by case: (leP t 1).
Qed.

(** Source for [allard_clamp_lipschitz]: supporting the Lipschitz
    constant 1 of the clamp [t |-> inf {1, sup {0, t}}]. *)
Lemma allard_clamp_lipschitz (a b : R) :
  `|Order.min 1 (Order.max 0 a) - Order.min 1 (Order.max 0 b)| <= `|a - b|.
Proof.
have h1 := ler_norm (a - b); have h2 := ler_norm (b - a); rewrite distrC in h2.
rewrite !allard_clampE ler_norml.
by case: (leP a 0)=> ha; case: (leP a 1)=> hb; case: (leP b 0)=> hc;
  case: (leP b 1)=> hd;
  apply/andP; split; lra.
Qed.

(** Source for [allard_height_bounds]: supporting the choice of the
    heights m / (N + 1) of the tents in blueprint new:countable_dense, with
    m = sup {0, floor (a (N + 1)) - 1}: they lie between a - 2 / (N + 1)
    and a - 1 / (N + 1) unless m = 0. *)
Lemma allard_height_bounds (a : R) (N : nat) : 0 <= a ->
  a - 2 / N.+1%:R <= ((Num.truncn (a * N.+1%:R)).-1)%:R / N.+1%:R /\
  (((Num.truncn (a * N.+1%:R)).-1)%:R / N.+1%:R <= a - 1 / N.+1%:R \/
    (Num.truncn (a * N.+1%:R)).-1 = 0%N).
Proof.
move=> ha; have hc : 0 < N.+1%:R :> R by exact: ltr0Sn.
have hc0 : N.+1%:R != 0 :> R by exact: lt0r_neq0.
have /andP [h1 h2] := truncn_itv (mulr_ge0 ha (ltW hc)).
move: h1 h2; case: (Num.truncn (a * N.+1%:R))=> [|k] /= h1 h2.
- split; last by right.
  rewrite mulr0n mul0r subr_le0 ler_pdivlMr //.
  rewrite mulr1n in h2; lra.
- rewrite !mulrSr in h1 h2; split.
  + rewrite ler_pdivlMr // mulrBl divfK //; lra.
  + left; rewrite ler_pdivrMr // mulrBl divfK //; lra.
Qed.

End Clamp.

Section Tents.
Variable R : realType.
Variable X : metricType R.
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation d := (@mdist R X).

(** Source for [mdist_lipschitz]: supporting the Lipschitz constant 1 of
    the distance from a point. *)
Lemma mdist_lipschitz (c x y : X) : `|d c x - d c y| <= d x y.
Proof.
have h1 := metric_triangle c y x; have h2 := metric_triangle c x y.
rewrite (metric_sym y x) in h1.
by rewrite ler_norml; apply/andP; split; lra.
Qed.

(** Source for [mdist_continuous]: supporting continuity of the distance
    from a point. *)
Lemma mdist_continuous (c : X) : continuous (fun x : X => (d c x : R)).
Proof.
move=> x; apply/(@cvgrPdist_lt R R^o)=> e he.
apply/nbhs_ballP; exists e=> // y; rewrite ballEmdist /= => hxy.
exact: le_lt_trans (mdist_lipschitz c x y) hxy.
Qed.

(** Source for [mdist_open_ball]: supporting openness of the open balls
    {y : |y - c| < r}. *)
Lemma mdist_open_ball (c : X) (r : R) : open [set y : X | d c y < r].
Proof.
apply: (@open_comp _ _ (fun y : X => (d c y : R)) [set t : R | t < r]);
  last exact: open_lt.
by move=> x _; exact: mdist_continuous.
Qed.

(** Source for [mdist_closed_ball]: supporting closedness of the closed
    balls {y : |y - c| <= r}. *)
Lemma mdist_closed_ball (c : X) (r : R) : closed [set y : X | d c y <= r].
Proof.
apply: (@preimage_closed _ _ (fun y : X => (d c y : R)) [set t : R | t <= r]);
  last exact: closed_le.
by move=> x _; exact: mdist_continuous.
Qed.

(** Source for [allard_tent]: supporting the tents of blueprint
    new:countable_dense: inf {1, sup {0, 2 - |x - c| / r}}, equal to 1 on
    the open ball of radius r about c and to 0 off the open ball of radius
    2 r. *)
Definition allard_tent (c : X) (r : R) (x : X) : R :=
  Order.min 1 (Order.max 0 (2 - d c x / r)).

(** Source for [allard_tent_bounds]: supporting 0 <= tent <= 1. *)
Lemma allard_tent_bounds c r x : 0 <= allard_tent c r x <= 1.
Proof.
rewrite /allard_tent allard_clampE.
by case: (leP (2 - d c x / r) 0)=> h0; case: (leP (2 - d c x / r) 1)=> h1;
  apply/andP; split; lra.
Qed.

(** Source for [allard_tent_one]: supporting the value 1 of a tent on the
    open ball of radius r. *)
Lemma allard_tent_one c r x : 0 < r -> d c x < r -> allard_tent c r x = 1.
Proof.
move=> hr hx; have h : d c x / r < 1 by rewrite ltr_pdivrMr // mul1r.
rewrite /allard_tent allard_clampE.
by case: (leP (2 - d c x / r) 0)=> h0; case: (leP (2 - d c x / r) 1)=> h1; lra.
Qed.

(** Source for [allard_tent_zero]: supporting the value 0 of a tent off the
    open ball of radius 2 r. *)
Lemma allard_tent_zero c r x : 0 < r -> 2 * r <= d c x -> allard_tent c r x = 0.
Proof.
move=> hr hx; have h : 2 <= d c x / r by rewrite ler_pdivlMr.
rewrite /allard_tent allard_clampE.
by case: (leP (2 - d c x / r) 0)=> h0; lra.
Qed.

(** Source for [allard_tent_continuous]: supporting continuity of the
    tents, with Lipschitz constant 1 / r. *)
Lemma allard_tent_continuous c r :
  0 < r -> continuous (allard_tent c r : X -> R).
Proof.
move=> hr x; apply/(@cvgrPdist_lt R R^o)=> e he.
apply/nbhs_ballP; exists (e * r); first exact: mulr_gt0.
move=> y; rewrite ballEmdist /= => hxy.
apply: le_lt_trans (allard_clamp_lipschitz _ _) _.
have -> : 2 - d c x / r - (2 - d c y / r) = (d c y - d c x) / r
  by rewrite mulrBl; lra.
rewrite normrM normfV (gtr0_norm hr) ltr_pdivrMr //.
by apply: le_lt_trans hxy; rewrite distrC; exact: mdist_lipschitz.
Qed.

(** Source for [allard_tent_compact]: supporting membership of a tent in
    K(X) when the closed ball of radius 2 r about its centre is compact. *)
Lemma allard_tent_compact c r :
  0 < r -> compact [set y : X | d c y <= 2 * r] -> K (allard_tent c r).
Proof.
move=> hr hc; split.
- exact (@allard_tent_continuous c r hr).
- have hsub : real_function_support (allard_tent c r) `<=`
  [set y : X | d c y <= 2 * r].
    apply: real_function_support_in_closed_set; first exact: mdist_closed_ball.
    move=> x hx; apply: allard_tent_zero=> //.
    by rewrite leNgt; apply/negP=> h; apply: hx; exact: ltW.
  exact: (subclosed_compact (@real_function_support_closed R X _) hc hsub).
Qed.

(** Source for [allard_K_sub]: supporting, in blueprint
    new:countable_dense, closure of K(X) under differences; the lattice
    laws of Federer 2.5.1 give only ordered differences. *)
Lemma allard_K_sub (f g : X -> R) : K f -> K g -> K (fun x => f x - g x).
Proof.
move=> hf [hg hgs].
have hng : K (fun x => -1 * g x).
  split; last by apply: (compact_support_unary_operation hgs)=> x ->;
    rewrite mulr0.
  move=> x; apply: (@continuousM R X (fun _ => -1) g x); last exact: hg.
  exact: cvg_cst.
have := function_lattice_add
  (@compactly_supported_continuous_functions_lattice R X) hf hng.
by rewrite (_ : (fun x => f x + -1 * g x) = (fun x => f x - g x)) //;
  apply: funext=> x; rewrite mulN1r.
Qed.

(** Source for [allard_compact_closed_ball]: supporting, in the proof of
    blueprint new:countable_dense, compactness of the small closed balls
    of a locally compact metric space. *)
Lemma allard_compact_closed_ball (x : X) : locally_compact [set: X] ->
  exists2 r : R, 0 < r & compact [set y : X | d x y <= r].
Proof.
move=> hlc; have [C hN [hC hCcl]] := hlc x Logic.I; rewrite withinET in hN.
move/nbhs_ballP: hN=> [e /= he hb].
exists (e / 2); first by rewrite divr_gt0.
apply: (subclosed_compact (@mdist_closed_ball x (e / 2)) hC)=> y /= hy.
by apply: hb; rewrite ballEmdist /=; lra.
Qed.

(** Source for [allard_lebesgue_radius]: supporting a Lebesgue number of
    the cover of a compact set S by the balls {y : |y - x| < rho(x)}: there
    is e > 0 such that each y in S lies in such a ball with e <= rho(x). *)
Lemma allard_lebesgue_radius (S : set X) (rho : X -> R) :
  compact S -> (forall x, 0 < rho x) ->
  exists2 e : R, 0 < e & forall y, S y -> exists x, d x y < rho x /\ e <= rho x.
Proof.
move=> hS hrho.
have hcov : S `<=` \bigcup_(x in S) [set y : X | d x y < rho x].
  by move=> y hy; exists y=> //=; rewrite mdistxx.
have hFin : finite_subset_cover S (fun x => [set y : X | d x y < rho x]) S.
  apply: (compact_open_finite_cover hS _ hcov)=> x _; exact: mdist_open_ball.
have [F _ hFc] := hFin.
exists (\big[Order.min/1]_(x <- F) rho x).
- apply: (big_ind (fun t : R => 0 < t)); first exact: ltr01.
  + by move=> a b ha hb; rewrite lt_min ha hb.
  + by move=> x _; exact: hrho.
- move=> y hy; have [x hx hxy] := hFc y hy; exists x; split=> //.
  exact: ge_bigmin_seq.
Qed.

(** Source for [allard_uniform_continuity]: supporting uniform continuity
    of the members of K(X), used in the proof of blueprint
    new:countable_dense to choose delta. *)
Lemma allard_uniform_continuity (f : X -> R) (e : R) : K f -> 0 < e ->
  exists2 r : R, 0 < r & forall y z, d y z < r -> `|f y - f z| < e.
Proof.
move=> [hfc0 hfs] he; have hfc : continuous (f : X -> R) := hfc0.
have he2 : 0 < e / 2 by rewrite divr_gt0.
have hloc : forall x, exists rho : R, 0 < rho /\ forall y, d x y < rho ->
  `|f x - f y| < e / 2.
  move=> x.
  have h1 : \forall y \near x, `|f x - f y| < e / 2.
    by move/(@cvgrPdist_lt R R^o): (hfc x)=> /(_ _ he2).
  move/nbhs_ballP: h1=> [rho hrho hb].
  exists rho; split=> // y hy; apply: hb; rewrite ballEmdist; exact: hy.
have [rho hrho] := choice hloc.
have hpos : forall x, 0 < rho x / 2 by move=> x; rewrite divr_gt0 // (hrho x).1.
have [r hr hL] := allard_lebesgue_radius hfs hpos.
have hone : forall y z, real_function_support f y -> d y z < r ->
  `|f y - f z| < e.
  move=> y z hy hyz; have [x [hxy hrx]] := hL y hy.
  have hxz : d x z < rho x by have := metric_triangle x y z; lra.
  have hxy' : d x y < rho x by lra.
  have h1 := (hrho x).2 y hxy'; have h2 := (hrho x).2 z hxz.
  move: h1 h2; rewrite !ltr_norml=> /andP [h1 h1'] /andP [h2 h2'].
  by apply/andP; split; lra.
exists r=> // y z hyz.
case: (pselect (real_function_support f y))=> hy; first exact: hone hy hyz.
case: (pselect (real_function_support f z))=> hz.
  by rewrite distrC; apply: hone hz _; rewrite metric_sym.
by rewrite (real_function_zero_off_support hy)
  (real_function_zero_off_support hz) subrr normr0.
Qed.

(** Source for [allard_tent_radius]: supporting the radii 1 / (n + 1) of
    the tents in blueprint new:countable_dense. *)
Definition allard_tent_radius (n : nat) : R := n.+1%:R^-1.

(** Source for [allard_tent_radius_gt0]: supporting positivity of the
    tent radii. *)
Lemma allard_tent_radius_gt0 n : 0 < allard_tent_radius n.
Proof. by rewrite /allard_tent_radius invr_gt0 ltr0Sn. Qed.

(** Source for [allard_tent_radius_small]: supporting the existence of
    arbitrarily small tent radii. *)
Lemma allard_tent_radius_small (e : R) :
  0 < e -> exists n, allard_tent_radius n <= e.
Proof.
move=> he; have hei : 0 <= e^-1 by rewrite invr_ge0 ltW.
have /andP [_ h] := truncn_itv hei.
exists (Num.truncn e^-1); rewrite /allard_tent_radius.
rewrite -[((Num.truncn e^-1).+1%:R)^-1]mul1r ler_pdivrMr ?ltr0Sn //.
by rewrite -ler_pdivrMl // mulr1; exact: ltW.
Qed.

Variable u : nat -> X.

(** Source for [allard_tent_sum]: supporting the finite maxima
    sup {m_k / (N + 1) t_k} of multiples of tents t_k with centres u(k)
    and radius 1 / (n + 1), indexed by the pairs (k, m_k) of a list. *)
Definition allard_tent_sum (N n : nat) (s : seq (nat * nat)) (x : X) : R :=
  \big[Order.max/0]_(p <- s)
    (p.2%:R / N.+1%:R * allard_tent (u p.1) (allard_tent_radius n) x).

(** Source for [allard_tent_valid]: supporting the admissible lists, whose
    tents have compact closed balls of twice their radius. *)
Definition allard_tent_valid (n : nat) (s : seq (nat * nat)) : Prop :=
  forall p, p \in s ->
    compact [set y : X | d (u p.1) y <= 2 * allard_tent_radius n].

(** Source for [allard_tent_sum_K]: supporting membership of the admissible
    tent maxima in K(X). *)
Lemma allard_tent_sum_K N n s :
  allard_tent_valid n s -> K (allard_tent_sum N n s).
Proof.
have hL := @compactly_supported_continuous_functions_lattice R X.
elim: s=> [|p s ih] hv.
- have -> : allard_tent_sum N n [::] = (fun _ => 0).
    by apply: funext=> x; rewrite /allard_tent_sum big_nil.
  exact: compactly_supported_zero_function.
- have -> : allard_tent_sum N n (p :: s) = (fun x => Order.max
      (p.2%:R / N.+1%:R * allard_tent (u p.1) (allard_tent_radius n) x)
        (allard_tent_sum N n s x)).
    by apply: funext=> x; rewrite /allard_tent_sum big_cons.
  apply: (function_lattice_maximum hL).
  + apply: (function_lattice_scale hL).
    * by apply: divr_ge0; exact: ler0n.
    * apply: allard_tent_compact; first exact: allard_tent_radius_gt0.
      by apply: hv; rewrite inE eqxx.
  + apply: ih=> q hq; apply: hv; by rewrite inE hq orbT.
Qed.

(** Source for [allard_tent_sum_ge0]: supporting nonnegativity of the
    tent maxima. *)
Lemma allard_tent_sum_ge0 N n s x : 0 <= allard_tent_sum N n s x.
Proof. exact: bigmax_ge_id. Qed.

(** Source for [allard_tent_sum_le]: supporting upper bounds of the tent
    maxima by upper bounds of their terms. *)
Lemma allard_tent_sum_le N n s x (m : R) : 0 <= m ->
  (forall p, p \in s ->
    p.2%:R / N.+1%:R * allard_tent (u p.1) (allard_tent_radius n) x <= m) ->
  allard_tent_sum N n s x <= m.
Proof. by move=> hm hp; rewrite /allard_tent_sum big_seq; exact: bigmax_le. Qed.

(** Source for [allard_tent_sum_ge]: supporting the lower bound of the tent
    maxima by each of their terms. *)
Lemma allard_tent_sum_ge N n s x p : p \in s ->
  p.2%:R / N.+1%:R * allard_tent (u p.1) (allard_tent_radius n) x <=
    allard_tent_sum N n s x.
Proof.
move=> hp; rewrite /allard_tent_sum.
exact: (le_bigmax_seq 0 p xpredT
  (fun q : nat * nat => q.2%:R / N.+1%:R * allard_tent (u q.1)
    (allard_tent_radius n) x) hp isT).
Qed.

Hypothesis hu : forall (y : X) (e : R), 0 < e -> exists k, d (u k) y < e.
Hypothesis hlc : locally_compact [set: X].

(** Source for [allard_tent_cover]: supporting the choice of the centres
    c_1, ..., c_p in the proof of blueprint new:countable_dense: a compact
    set S is covered by finitely many open balls of any small radius r
    about points u(k) whose closed balls of radius 2 r are compact. *)
Lemma allard_tent_cover (S : set X) : compact S ->
  exists2 delta : R, 0 < delta & forall r : R, 0 < r -> 3 * r <= delta ->
    exists s : seq nat, (forall k, k \in s ->
      compact [set y : X | d (u k) y <= 2 * r]) /\
      forall y, S y -> exists2 k, k \in s & d (u k) y < r.
Proof.
move=> hS.
have hloc : forall x : X, exists rho : R, 0 < rho /\
  compact [set y : X | d x y <= rho].
  by move=> x; have [rho hrho hc] :=
    @allard_compact_closed_ball x hlc; exists rho.
have [rho hrho] := choice hloc.
have hpos : forall x, 0 < rho x / 2 by move=> x; rewrite divr_gt0 // (hrho x).1.
have [delta hdelta hL] := allard_lebesgue_radius hS hpos.
exists delta=> // r hr h3r.
pose V := [set k : nat | compact [set y : X | d (u k) y <= 2 * r]].
have hcov : S `<=` \bigcup_(k in V) [set y : X | d (u k) y < r].
  move=> y hy; have [x [hxy hdx]] := hL y hy; have [k hk] := hu y hr.
  exists k=> //; rewrite /V /=.
  apply: (subclosed_compact (@mdist_closed_ball (u k) (2 * r))
    (hrho x).2)=> z /= hz.
  have h1 := metric_triangle x y (u k); have h2 := metric_triangle x (u k) z.
  rewrite (metric_sym y (u k)) in h1; lra.
have hFin : finite_subset_cover V (fun k => [set y : X | d (u k) y < r]) S.
  apply: (compact_open_finite_cover hS _ hcov)=> k _; exact: mdist_open_ball.
have [F hFV hFc] := hFin.
exists F; split.
- by move=> k hk; have := hFV k hk; rewrite inE.
- by move=> y hy; have [k hk hky] := hFc y hy; exists k.
Qed.

(** Source for [allard_tent_sum_approx]: supporting the approximation step
    in the proof of blueprint new:countable_dense, here by tent maxima from
    below: for f >= 0 in K(X) and every N there is an admissible tent
    maximum T with T <= f <= T + 3 / (N + 1). *)
Lemma allard_tent_sum_approx (f : X -> R) (N : nat) :
  K f -> (forall x, 0 <= f x) ->
  exists n s, allard_tent_valid n s /\ forall x,
    allard_tent_sum N n s x <= f x /\
      f x - allard_tent_sum N n s x <= 3 / N.+1%:R.
Proof.
move=> hf hf0.
have hc : 0 < N.+1%:R :> R by exact: ltr0Sn.
have he : 0 < 1 / N.+1%:R :> R by rewrite divr_gt0.
have [d1 hd1 hunif] := allard_uniform_continuity hf he.
have hS : compact (real_function_support f) := hf.2.
have [d2 hd2 hcov] := allard_tent_cover hS.
have hmin : 0 < Order.min (d1 / 3) (d2 / 3) by rewrite lt_min !divr_gt0.
have [n hn] := allard_tent_radius_small hmin.
have hr : 0 < allard_tent_radius n := allard_tent_radius_gt0 n.
have hr1 : allard_tent_radius n <= d1 / 3
  by apply: le_trans hn _; rewrite ge_min lexx.
have hr2 : allard_tent_radius n <= d2 / 3
  by apply: le_trans hn _; rewrite ge_min lexx orbT.
have h3r : 3 * allard_tent_radius n <= d2 by lra.
have [sc [hscc hscS]] := hcov _ hr h3r.
exists n, [seq (k, (Num.truncn (f (u k) * N.+1%:R)).-1) | k <- sc]; split.
- by move=> p /mapP [k hk ->] /=; exact: hscc.
- move=> x; split.
  + apply: allard_tent_sum_le; first exact: hf0.
    move=> p /mapP [k hk ->] /=.
    have [hb1 hb2] := @allard_height_bounds R (f (u k)) N (hf0 (u k)).
    move: hb1 hb2; set mk := (Num.truncn (f (u k) * N.+1%:R)).-1;
      clearbody mk=> hb1 hb2.
    have /andP [ht0 ht1] := @allard_tent_bounds (u k) (allard_tent_radius n) x.
    case: (leP (2 * allard_tent_radius n) (d (u k) x))=> hkx.
    * by rewrite allard_tent_zero // mulr0; exact: hf0.
    * have hkx' : d (u k) x < d1 by lra.
      have := hunif _ _ hkx'; rewrite ltr_norml=> /andP [hux1 hux2].
      case: hb2=> [hb2|hb2].
      -- have hm0 : 0 <= mk%:R / N.+1%:R :> R
        by apply: divr_ge0; [exact: ler0n | exact: ltW].
         apply: le_trans (ler_piMr hm0 ht1) _.
         set ic := (N.+1%:R : R)^-1 in hb2 hux2 *; set q := mk%:R * ic in hb2 *.
         clearbody ic q; lra.
      -- by rewrite hb2 mulr0n !mul0r; exact: hf0.
  + case: (pselect (real_function_support f x))=> hx.
    * have [k hk hkx] := hscS x hx.
      have [hb1 _] := @allard_height_bounds R (f (u k)) N (hf0 (u k)).
      have hp : (k, (Num.truncn (f (u k) * N.+1%:R)).-1) \in
          [seq (k, (Num.truncn (f (u k) * N.+1%:R)).-1) | k <- sc]
            by apply/mapP; exists k.
      have := @allard_tent_sum_ge N n _ x _ hp;
      rewrite /= allard_tent_one // mulr1=> hT.
      have hkx' : d (u k) x < d1 by lra.
      have := hunif _ _ hkx'; rewrite ltr_norml=> /andP [hux1 hux2].
      move: hb1 hT; set T := allard_tent_sum _ _ _ x; clearbody T.
      set mk := (Num.truncn (f (u k) * N.+1%:R)).-1; clearbody mk=> hb1 hT.
      set ic := (N.+1%:R : R)^-1 in hb1 hT hux1 hux2 *;
      set q := mk%:R * ic in hb1 hT.
      clearbody ic q; lra.
    * rewrite (real_function_zero_off_support hx) sub0r.
      apply: (@le_trans _ _ 0); first by rewrite oppr_le0 allard_tent_sum_ge0.
      by rewrite divr_ge0 // ltW.
Qed.

(** Source for [allard_tent_cutoff]: supporting the functions l_j of
    blueprint new:countable_dense: for compact S there is an admissible
    tent maximum with values in [0, 1], equal to 1 on S. *)
Lemma allard_tent_cutoff (S : set X) : compact S ->
  exists n s, allard_tent_valid n s /\
    (forall x, 0 <= allard_tent_sum 0 n s x <= 1) /\
    forall x, S x -> allard_tent_sum 0 n s x = 1.
Proof.
move=> hS; have [d2 hd2 hcov] := allard_tent_cover hS.
have hd3 : 0 < d2 / 3 by rewrite divr_gt0.
have [n hn] := allard_tent_radius_small hd3.
have hr : 0 < allard_tent_radius n := allard_tent_radius_gt0 n.
have h3r : 3 * allard_tent_radius n <= d2 by lra.
have [sc [hscc hscS]] := hcov _ hr h3r.
have hle : forall x, allard_tent_sum 0 n [seq (k, 1%N) | k <- sc] x <= 1.
  move=> x; apply: allard_tent_sum_le=> // p /mapP [k hk ->] /=.
  rewrite !mulr1n divr1 mul1r.
  by have /andP [] := @allard_tent_bounds (u k) (allard_tent_radius n) x.
exists n, [seq (k, 1%N) | k <- sc]; split; [|split].
- by move=> p /mapP [k hk ->] /=; exact: hscc.
- by move=> x; rewrite allard_tent_sum_ge0 hle.
- move=> x hx; have [k hk hkx] := hscS x hx; apply: le_anti; rewrite hle /=.
  have hp : (k, 1%N) \in [seq (k, 1%N) | k <- sc] by apply/mapP; exists k.
  have := @allard_tent_sum_ge 0 n _ x _ hp.
  by rewrite /= allard_tent_one // !mulr1n divr1 mul1r.
Qed.

End Tents.

Section CountableDense.
Variable R : realType.
Variable X : metricType R.
Variable Q : set X.
Hypothesis hQc : countable Q.
Hypothesis hQd : dense Q.
Hypothesis hlc : locally_compact [set: X].
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation d := (@mdist R X).

(** Source for [new_countable_dense]: blueprint new:countable_dense,
    supporting Allard 2.6(3), printed p. 426.  There are l_1, l_2, ... in
    K(X) with 0 <= l_j <= 1 and a countable subset D of K(X) containing
    them such that, for every f in K(X), some j and g_1, g_2, ... in D
    satisfy |f(x) - g_i(x)| <= i^-1 l_j(x) for x in X; the index i starts
    at 0 here, so i + 1 replaces i. *)
Theorem new_countable_dense :
  exists (l : nat -> X -> R) (D : set (X -> R)),
    [/\ countable D, D `<=` K, (forall j, D (l j)),
      (forall j x, 0 <= l j x <= 1) &
      forall f, K f -> exists j (g : nat -> X -> R), (forall i, D (g i)) /\
        forall i x, `|f x - g i x| <= i.+1%:R^-1 * l j x].
Proof.
have hL := @compactly_supported_continuous_functions_lattice R X.
case: (pselect (exists x : X, True))=> [[x0 _]|hX]; last first.
  exists (fun _ _ => 0), [set (fun _ : X => (0 : R))]; split.
  - exact: countable1.
  - by move=> g ->; exact: compactly_supported_zero_function.
  - by [].
  - by move=> j x; rewrite lexx ler01.
  - move=> f hf; exists 0%N, (fun _ _ => 0); split=> // i x.
    by exfalso; apply: hX; exists x.
have [u [hu1 hu2]] := @countable_default_enumeration X Q x0 hQc.
have hu : forall (y : X) (e : R), 0 < e -> exists k, d (u k) y < e.
  move=> y e he.
  have hO : [set z : X | d y z < e] !=set0 by exists y; rewrite /= mdistxx.
  have [q [hq1 hq2]] := hQd hO (@mdist_open_ball R X y e).
  by have [k hk] := hu2 q hq2; exists k; rewrite hk metric_sym.
pose V := [set p : nat * nat * seq (nat * nat) | allard_tent_valid u p.1.2 p.2].
pose F (p : nat * nat * seq (nat * nat)) := allard_tent_sum u p.1.1 p.1.2 p.2.
pose Dp := F @` V.
pose D := [set (fun x => g.1 x - g.2 x) | g in Dp `*` Dp].
pose Lp := [set p : nat * nat * seq (nat * nat) | V p /\ forall x,
  0 <= F p x <= 1].
have hF0 : forall x, F (0%N, 0%N, [::]) x = 0
  by move=> x; rewrite /F /allard_tent_sum big_nil.
have hV0 : V (0%N, 0%N, [::]) by move=> p; rewrite in_nil.
have hLp0 : Lp (0%N, 0%N, [::]) by split=> // x; rewrite hF0 lexx ler01.
have [w [hw1 hw2]] :=
  @countable_default_enumeration _ Lp (0%N, 0%N, [::]) (countableP Lp).
have hw : forall j, Lp (w j) by move=> j; case: (hw1 j)=> [h|->].
have hDpK : Dp `<=` K by move=> _ [p hp <-]; exact: allard_tent_sum_K.
have hDpc : countable Dp := card_le_trans (card_image_le F V) (countableP V).
exists (fun j => F (w j)), D; split.
- exact: card_le_trans (card_image_le _ _) (countableX hDpc hDpc).
- by move=> _ [[g1 g2] [hg1 hg2] <-]; apply: allard_K_sub; apply: hDpK.
- move=> j; exists (F (w j), F (0%N, 0%N, [::])).
  + by split; [exists (w j) => //; exact: (hw j).1 | exists (0%N, 0%N, [::])].
  + by apply: funext=> x /=; rewrite hF0 subr0.
- by move=> j x; exact: (hw j).2 x.
move=> f hf.
have hS : compact (real_function_support f) := hf.2.
have [n0 [s0 [hv0 [hb0 h10]]]] := allard_tent_cutoff hu hlc hS.
have hLc : Lp (0%N, n0, s0) by split.
have [j hj] := hw2 _ hLc.
exists j.
have hfp : K (fun x => Order.max (f x) 0) :=
  function_lattice_positive_part hL hf.
have hfn : K (fun x => Order.max (- f x) 0) :=
  function_lattice_negative_part hL hf.
have hfp0 : forall x, 0 <= Order.max (f x) 0
  by move=> x; rewrite le_max lexx orbT.
have hfn0 : forall x, 0 <= Order.max (- f x) 0
  by move=> x; rewrite le_max lexx orbT.
have hg : forall i, exists g, D g /\ forall x,
  `|f x - g x| <= i.+1%:R^-1 * F (w j) x.
  move=> i.
  have hM : 3 / (3 * i + 2).+1%:R = i.+1%:R^-1 :> R.
    rewrite (_ : (3 * i + 2).+1 = 3 * i.+1)%N; last by rewrite mulnSr -addnS.
    by rewrite natrM invfM mulrA mulfV ?mul1r // pnatr_eq0.
  have [n1 [s1 [hv1 h1]]] :=
    allard_tent_sum_approx hu hlc (3 * i + 2)%N hfp hfp0.
  have [n2 [s2 [hv2 h2]]] :=
    allard_tent_sum_approx hu hlc (3 * i + 2)%N hfn hfn0.
  exists (fun x => allard_tent_sum u (3 * i + 2) n1 s1 x - allard_tent_sum u
    (3 * i + 2) n2 s2 x).
  split.
  - exists (allard_tent_sum u (3 * i + 2) n1 s1,
    allard_tent_sum u (3 * i + 2) n2 s2)=> //.
    by split; [exists ((3 * i + 2)%N, n1, s1) | exists ((3 * i + 2)%N, n2, s2)].
  - move=> x; have [hp1 hp2] := h1 x; have [hn1 hn2] := h2 x.
    have hp0 := @allard_tent_sum_ge0 R X u (3 * i + 2) n1 s1 x.
    have hn0 := @allard_tent_sum_ge0 R X u (3 * i + 2) n2 s2 x.
    rewrite hM in hp2 hn2.
    have hl := (hw j).2 x; move/andP: hl=> [hl0 hl1].
    rewrite hj /F /= in hl0 hl1 *.
    case: (pselect (real_function_support f x))=> hx.
    + rewrite h10 // mulr1.
      have hfx : f x = Order.max (f x) 0 - Order.max (- f x) 0.
        by case: (leP (f x) 0)=> hc1; case: (leP (- f x) 0)=> hc2; lra.
      move: hp1 hp2 hn1 hn2 hp0 hn0 hfx.
      move: (allard_tent_sum u (3 * i + 2) n1 s1 x)
        (allard_tent_sum u (3 * i + 2) n2 s2 x).
      move: (Order.max (f x) 0) (Order.max (- f x) 0) (i.+1%:R^-1 : R)=>
        a b M tp tn.
      move=> hp1 hp2 hn1 hn2 hp0 hn0 hfx.
      by rewrite ler_norml; apply/andP; split; lra.
    + have hfx0 : f x = 0 := real_function_zero_off_support hx.
      rewrite hfx0 oppr0 maxxx in hp1 hn1.
      have -> : f x - (allard_tent_sum u (3 * i + 2) n1 s1 x - allard_tent_sum u
        (3 * i + 2) n2 s2 x) = 0.
        by rewrite hfx0; lra.
      by rewrite normr0; apply: mulr_ge0=> //; rewrite invr_ge0 ler0n.
have [g hg'] := choice hg.
by exists g; split=> [i|i x]; [exact: (hg' i).1 | exact: (hg' i).2 x].
Qed.

End CountableDense.

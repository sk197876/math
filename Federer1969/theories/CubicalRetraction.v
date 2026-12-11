(** Federer (1969), 4.2.6, pp. 402–403: the functions
      u_m : R^n -> R  and  sigma_m : R^n ~ W''_(n-m-1) -> W'_m.
    Federer characterises them by the condition: if x in R^n, z in Z^n_n
    and |x_i - z_i| <= 1 for i = 1, ..., n, then
      0 <= u_m(x) = theta_m(x - z) <= 1,
    and, if x is not in W''_(n-m-1), sigma_m(x) is the point y with
      y_i - z_i = (x_i - z_i)/u_m(x)   whenever |x_i - z_i| <= u_m(x),
      y_i - z_i = sign(x_i - z_i)      whenever |x_i - z_i| >= u_m(x).
    Here the functions are defined with the nearest even integer
    z_i = cubical_even_round(x_i), and the printed condition is proved
    for every admissible z (this is the consistency remark of p. 403).
    The map sigma_m is represented by a total function on R^n; only its
    values on R^n ~ W''_(n-m-1) = {x : u_m(x) > 0} are meaningful, and
    every statement about sigma_m below assumes u_m(x) > 0.
    Proved here: the consistency, W''_(n-m-1) = {u_m = 0}, u_m = 1 and
    sigma_m = id on W'_m, sigma_m maps into W'_m, Lip(u_m) <= 1,
    |sigma_m(x) - x| <= n^(1/2), u_m <= u_(m+1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm EuclideanCoordinateMetric EuclideanCubeRadius
  CubicalSkeletonParity CubicalSkeleton CubicalRetractionOrder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalClamp.
Variable R : realType.
Implicit Types (s t u v : R).

(** Source for [cubical_clamp]: the truncation to [-1, 1] that merges
    the two cases of the definition of sigma_m, Federer 4.2.6, p. 403:
    s if |s| <= 1 and sign(s) if |s| >= 1. *)
Definition cubical_clamp s : R := Num.max (-1) (Num.min 1 s).

Lemma cubical_clamp_id s : -1 <= s <= 1 -> cubical_clamp s = s.
Proof.
case/andP=> h1 h2; rewrite /cubical_clamp.
by rewrite (min_idPr h2) (max_idPr h1).
Qed.

Lemma cubical_clamp_ge1 s : 1 <= s -> cubical_clamp s = 1.
Proof.
move=> h; rewrite /cubical_clamp (min_idPl h).
by apply/max_idPr; lra.
Qed.

Lemma cubical_clamp_le1 s : s <= -1 -> cubical_clamp s = -1.
Proof.
move=> h; rewrite /cubical_clamp.
have h1 : Num.min 1 s = s by apply/min_idPr; lra.
by rewrite h1; apply/max_idPl.
Qed.

Lemma cubical_clamp_cases s :
  [\/ -1 <= s <= 1 /\ cubical_clamp s = s,
      1 <= s /\ cubical_clamp s = 1 |
      s <= -1 /\ cubical_clamp s = -1].
Proof.
have : (-1 <= s <= 1) \/ 1 <= s \/ s <= -1.
  by case: (lerP s 1); case: (lerP (-1) s)=> h1 h2; lra.
case=> [h|[h|h]].
- by apply: Or31; split=> //; apply: cubical_clamp_id.
- by apply: Or32; split=> //; apply: cubical_clamp_ge1.
- by apply: Or33; split=> //; apply: cubical_clamp_le1.
Qed.

Lemma cubical_clamp_bound s : `|cubical_clamp s| <= 1.
Proof.
by rewrite ler_norml; case: (cubical_clamp_cases s)=> [[h ->]|[h ->]|[h ->]];
  rewrite ?lexx //; lra.
Qed.

Lemma cubical_clamp_lipschitz s t :
  `|cubical_clamp s - cubical_clamp t| <= `|s - t|.
Proof.
wlog: s t / t <= s => [hw|hst].
  case/orP: (le_total t s)=> h; first exact: (hw s t h).
  by rewrite distrC [`|s - t|]distrC; exact: (hw t s h).
rewrite [`|s - t|]ger0_norm ?subr_ge0 // ler_norml.
case: (cubical_clamp_cases s)=> [[h ->]|[h ->]|[h ->]];
  case: (cubical_clamp_cases t)=> [[h' ->]|[h' ->]|[h' ->]];
  apply/andP; split; lra.
Qed.

(** Supporting: the value on an odd boundary point, |t| = 1. *)
Lemma cubical_clamp_unit t u : `|t| = 1 -> 0 < u <= 1 ->
  cubical_clamp (t / u) = t.
Proof.
move=> ht /andP [hu hu1].
have h1 : 1 <= 1 / u by rewrite ler_pdivlMr // mul1r.
have [htp|htn] : t = 1 \/ t = -1.
  by move/eqP: ht; rewrite eqr_norml => /andP [/orP [] /eqP -> _];
    [left|right].
- by rewrite htp cubical_clamp_ge1.
- by rewrite htn mulNr cubical_clamp_le1 // lerN2.
Qed.

End CubicalClamp.

Section CubicalRetraction.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Implicit Types (x y z : X) (m : nat).

(** Source for [cubical_retraction_weight]: the function u_m of
    Federer 4.2.6, p. 403: u_n = 1 and, for m < n, u_m(x) =
    theta_m(x - z) for z in Z^n_n with |x_i - z_i| <= 1. *)
Definition cubical_retraction_weight m x : R :=
  if (m < n)%N then
    cubical_order_statistic (fun i => cubical_even_distance (x i)) m
  else 1.

Local Notation u := cubical_retraction_weight.

Lemma cubical_coordinate_subE x y i : (x - y) i = x i - y i.
Proof. by rewrite !ffunE. Qed.

(** Source for [cubical_retraction]: the function sigma_m of
    Federer 4.2.6, p. 403, with z_i the nearest even integer to x_i;
    sigma_n is the identity.  Only values with u_m(x) > 0 matter. *)
Definition cubical_retraction m x : X :=
  [ffun i => cubical_even_round (x i) +
    cubical_clamp ((x i - cubical_even_round (x i)) / u m x)].

Local Notation sigma := cubical_retraction.

(** Source for [cubical_retraction_domain]: the domain
    R^n ~ W''_(n-m-1) of sigma_m, Federer 4.2.6, p. 402. *)
Definition cubical_retraction_domain m : set X := [set x | 0 < u m x].

Lemma cubical_retraction_weight_full x : u n x = 1.
Proof. by rewrite /u ltnn. Qed.

(** Source for [federer_4_2_6_weight_bounds]: 0 <= u_m(x) <= 1,
    Federer 4.2.6, p. 403. *)
Theorem federer_4_2_6_weight_bounds m x : 0 <= u m x <= 1.
Proof.
rewrite /u; case: ltnP=> hm; last by rewrite ler01 lexx.
apply: cubical_order_statistic_bounds=> // i.
by rewrite cubical_even_distance_ge0 cubical_even_distance_le1.
Qed.

(** Supporting: the even lattice points z of Z^n_n. *)
Definition cubical_even_point z : Prop := forall i, cubical_even (z i).

Lemma cubical_even_point_lattice z :
  cubical_even_point z <-> cubical_lattice n n z.
Proof.
split=> [hz|[he ho] i].
- split.
  + by rewrite -[RHS]card_ord; apply: eq_card=> i; rewrite !inE hz.
  + rewrite subnn; apply: eq_card0=> i; rewrite !inE.
    exact: negbTE (cubical_even_odd (hz i)).
- have : [pred i | cubical_even (z i)] =i 'I_n.
    by apply/subset_cardP; rewrite ?he ?card_ord ?subset_predT.
  by move=> /(_ i); rewrite !inE.
Qed.

(** Source for [federer_4_2_6_weight_lattice]: u_m(x) = theta_m(x - z)
    for every z in Z^n_n with |x_i - z_i| <= 1, Federer 4.2.6, p. 403;
    theta_m is applied to the absolute values (|x_i - z_i|)_i. *)
Theorem federer_4_2_6_weight_lattice m x z :
  (m < n)%N -> cubical_even_point z -> (forall i, `|x i - z i| <= 1) ->
  u m x = cubical_order_statistic (fun i => `|x i - z i|) m.
Proof.
move=> hm hz hxz; rewrite /u hm; congr cubical_order_statistic.
by apply: funext=> i; exact: cubical_even_distance_eq.
Qed.

(** Supporting: two admissible even integers either agree or both lie
    at distance one. *)
Lemma cubical_even_round_close t (w : R) :
  cubical_even w -> `|t - w| <= 1 ->
  w = cubical_even_round t \/
    (`|t - w| = 1 /\ `|t - cubical_even_round t| = 1).
Proof.
move=> hw htw.
have [<-|hne] := eqVneq w (cubical_even_round t); first by left.
right; have := cubical_even_far hw (cubical_even_round_even t) hne.
have [h1 h2] := cubical_even_round_bounds t.
have hd : `|t - cubical_even_round t| <= 1.
  by rewrite ler_norml; apply/andP; split; lra.
have := ler_distD t w (cubical_even_round t).
rewrite [`|w - t|]distrC=> htri h.
have hd' := cubical_even_distance_eq hw htw.
rewrite /cubical_even_distance in hd'.
split; lra.
Qed.

(** Source for [federer_4_2_6_retraction_lattice]: the printed
    characterisation of sigma_m(x) for every z in Z^n_n with
    |x_i - z_i| <= 1, in the merged form
    sigma_m(x)_i - z_i = clamp((x_i - z_i)/u_m(x)),
    Federer 4.2.6, p. 403 (consistency remark included). *)
Theorem federer_4_2_6_retraction_lattice m x z :
  cubical_even_point z -> (forall i, `|x i - z i| <= 1) -> 0 < u m x ->
  forall i, sigma m x i = z i + cubical_clamp ((x i - z i) / u m x).
Proof.
move=> hz hxz hu i; rewrite /sigma ffunE.
have [hu0 hu1] := andP (federer_4_2_6_weight_bounds m x).
case: (cubical_even_round_close (hz i) (hxz i))=> [<-|[h1 h2]] //.
rewrite !cubical_clamp_unit ?hu ?hu1 //.
by rewrite addrC subrK [RHS]addrC subrK.
Qed.

(** Source for [federer_4_2_6_retraction_cases]: the two printed
    cases of the definition of sigma_m, Federer 4.2.6, p. 403. *)
Theorem federer_4_2_6_retraction_cases m x z i :
  cubical_even_point z -> (forall i, `|x i - z i| <= 1) -> 0 < u m x ->
  (`|x i - z i| <= u m x -> sigma m x i - z i = (x i - z i) / u m x) /\
  (u m x <= `|x i - z i| ->
    sigma m x i - z i = Num.sg (x i - z i)).
Proof.
move=> hz hxz hu.
have e c : z i + c - z i = c by rewrite addrC addKr.
rewrite (federer_4_2_6_retraction_lattice hz hxz hu) e; split=> h.
- apply: cubical_clamp_id; rewrite -ler_norml.
  by rewrite normrM normfV (gtr0_norm hu) ler_pdivrMr // mul1r.
- have [hneg|hpos] := ltrP (x i - z i) 0.
  + rewrite ltr0_sg // cubical_clamp_le1 //.
    rewrite ler_pdivrMr // mulN1r; rewrite ltr0_norm // in h; lra.
  + have hne : x i - z i != 0.
      by apply/eqP=> h0; rewrite h0 normr0 in h; lra.
    rewrite gtr0_sg ?lt_neqAle 1?eq_sym ?hne // cubical_clamp_ge1 //.
    by rewrite ler_pdivlMr // mul1r; rewrite ger0_norm // in h.
Qed.

Let card_le x (P : pred 'I_n) : (#|[pred i | P i]| <= n)%N.
Proof. by rewrite -[X in (_ <= X)%N]card_ord max_card. Qed.

(** Source for [federer_4_2_6_weight_zero]: W''_(n-m-1) = {x : u_m(x)
    = 0} ("Clearly"), Federer 4.2.6, p. 403. *)
Theorem federer_4_2_6_weight_zero m :
  (m < n)%N -> cubical_dual_skeleton n (n - m.+1) = [set x | u m x = 0].
Proof.
move=> hm; rewrite federer_4_2_5_dual_skeleton.
have -> : (n - (n - m.+1))%N = m.+1 by rewrite subKn.
apply/seteqP; split=> x /=.
- move=> hcard; apply/eqP; rewrite eq_le.
  have [-> _] := andP (federer_4_2_6_weight_bounds m x); rewrite andbT.
  rewrite /u hm; apply: cubical_order_statistic_le=> //.
  apply: leq_trans hcard _; apply: subset_leq_card.
  apply/fintype.subsetP=> i; rewrite !inE=> he.
  by rewrite -(cubical_even_distance0) in he; rewrite (eqP he).
- rewrite /u hm=> h0.
  have := cubical_order_statistic_lower
    (fun i => cubical_even_distance (x i)) hm.
  rewrite h0=> h; apply: leq_trans h _; apply: subset_leq_card.
  apply/fintype.subsetP=> i; rewrite !inE=> hi.
  rewrite -cubical_even_distance0 eq_le hi.
  exact: cubical_even_distance_ge0.
Qed.

(** Source for [federer_4_2_6_weight_positive]: x is not in
    W''_(n-m-1) if and only if u_m(x) > 0, Federer 4.2.6, p. 403. *)
Theorem federer_4_2_6_weight_positive m x :
  (m < n)%N -> ~ cubical_dual_skeleton n (n - m.+1) x <-> 0 < u m x.
Proof.
move=> hm; rewrite (federer_4_2_6_weight_zero hm) /=.
have [h0 _] := andP (federer_4_2_6_weight_bounds m x).
rewrite lt_neqAle h0 andbT; split=> [h|/eqP h e].
- by apply/eqP=> e; apply: h; rewrite e.
- by apply: h; rewrite e.
Qed.

(** Source for [federer_4_2_6_skeleton_fixed]: "In case x in W'_m ...
    u_m(x) = 1 and sigma_m(x) = x", Federer 4.2.6, p. 403. *)
Theorem federer_4_2_6_skeleton_fixed m x :
  (m <= n)%N -> cubical_skeleton n m x -> u m x = 1 /\ sigma m x = x.
Proof.
move=> hmn hx.
have hu : u m x = 1.
  have [hm|hm] := ltnP m n; last by rewrite /u ltnNge hm.
  apply/eqP; rewrite eq_le.
  have [_ ->] := andP (federer_4_2_6_weight_bounds m x).
  rewrite /= /u hm; apply: cubical_order_statistic_ge=> //.
  rewrite federer_4_2_5_skeleton /= in hx.
  apply: leq_trans hx _; apply: subset_leq_card.
  apply/fintype.subsetP=> i; rewrite !inE=> ho.
  by rewrite -cubical_even_distance1 in ho; rewrite (eqP ho).
split=> //; apply/ffunP=> i; rewrite /sigma ffunE hu divr1.
rewrite cubical_clamp_id; first by rewrite addrC subrK.
have [h1 h2] := cubical_even_round_bounds (x i).
by apply/andP; split; lra.
Qed.

(** Source for [federer_4_2_6_retraction_skeleton]: sigma_m maps
    R^n ~ W''_(n-m-1) into W'_m, Federer 4.2.6, p. 403. *)
Theorem federer_4_2_6_retraction_skeleton m x :
  (m <= n)%N -> 0 < u m x -> cubical_skeleton n m (sigma m x).
Proof.
move=> hmn hu; rewrite federer_4_2_5_skeleton /=.
have [hm|hmeq] := ltnP m n; last first.
  have -> : m = n by apply/eqP; rewrite eqn_leq hmn hmeq.
  by rewrite subnn.
apply: leq_trans (cubical_order_statistic_upper
  (fun i => cubical_even_distance (x i)) hm) _.
apply: subset_leq_card; apply/fintype.subsetP=> i; rewrite !inE=> hi.
rewrite /sigma ffunE.
have he := cubical_even_round_even (x i).
rewrite -/(u m x) /u hm in hi hu *.
set th := cubical_order_statistic _ _ in hi hu *.
have hd : th <= `|x i - cubical_even_round (x i)| by exact: hi.
have [hneg|hpos] := ltrP (x i - cubical_even_round (x i)) 0.
- rewrite cubical_clamp_le1; last first.
    rewrite ler_pdivrMr // mulN1r; rewrite ltr0_norm // in hd; lra.
  case/cubical_evenP: he=> k ->; apply/cubical_oddP; exists (k - 1).
  by rewrite intrB; lra.
- rewrite cubical_clamp_ge1; last first.
    by rewrite ler_pdivlMr // mul1r; rewrite ger0_norm // in hd.
  by case/cubical_evenP: he=> k ->; apply/cubical_oddP; exists k.
Qed.

(** Source for [federer_4_2_6_weight_lipschitz]: Lip(u_m) <= 1
    ("One readily verifies"), Federer 4.2.6, p. 403. *)
Theorem federer_4_2_6_weight_lipschitz m x y :
  `|u m x - u m y| <= NX (x - y).
Proof.
rewrite /u; case: ltnP=> hm; last first.
  by rewrite subrr normr0; exact: inner_norm_nonnegative.
apply: cubical_order_statistic_lipschitz=> // i.
apply: le_trans (cubical_even_distance_lipschitz _ _) _.
have := euclidean_coordinate_norm_bound i (x - y).
by rewrite !ffunE.
Qed.

(** Source for [federer_4_2_6_retraction_displacement]:
    |sigma_m(x) - x| <= n^(1/2), Federer 4.2.6, p. 403; Federer writes
    "whenever x in R^n", sigma_m being defined on R^n ~ W''_(n-m-1). *)
Theorem federer_4_2_6_retraction_displacement m x :
  0 < u m x -> NX (sigma m x - x) <= Num.sqrt n%:R.
Proof.
move=> hu; rewrite -[X in _ <= X]mulr1.
apply: euclidean_coordinate_cube_norm_bound=> [|i]; first exact: ler01.
rewrite cubical_coordinate_subE /sigma ffunE.
have [h1 h2] := cubical_even_round_bounds (x i).
have [_ hu1] := andP (federer_4_2_6_weight_bounds m x).
set s := x i - cubical_even_round (x i) in h1 h2 *.
have -> : cubical_even_round (x i) + cubical_clamp (s / u m x) - x i =
    cubical_clamp (s / u m x) - s by rewrite /s; lra.
have [hneg|hpos] := ltrP s 0.
- have hsu : s / u m x <= s.
    by rewrite ler_pdivrMr //; nra.
  rewrite ler_norml; case: (cubical_clamp_cases (s / u m x))
    => [[h ->]|[h ->]|[h ->]]; apply/andP; split; lra.
- have hsu : s <= s / u m x.
    by rewrite ler_pdivlMr //; nra.
  rewrite ler_norml; case: (cubical_clamp_cases (s / u m x))
    => [[h ->]|[h ->]|[h ->]]; apply/andP; split; lra.
Qed.

(** Source for [federer_4_2_6_weight_succ]: u_m <= u_(m+1),
    Federer 4.2.6, p. 404 ("Similarly we verify"). *)
Theorem federer_4_2_6_weight_succ m x : (m < n)%N -> u m x <= u m.+1 x.
Proof.
move=> hm; rewrite /u hm; case: ltnP=> hm1.
- exact: cubical_order_statistic_succ.
- have := federer_4_2_6_weight_bounds m x; rewrite /u hm.
  by case/andP.
Qed.

End CubicalRetraction.

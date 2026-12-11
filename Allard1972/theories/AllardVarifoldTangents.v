(** Allard (1972), 3.4(1)–(3), printed p. 431, for M = U = R^n. If
    Θ^{*k}(‖V‖, a) < ∞, then VarTan(V, a) is compact and nonempty
    ([allard_3_4_1]). If Θ^k(‖V‖, a) ∈ R and C ∈ VarTan(V, a), then
    ‖C‖ B(0, r) = Θ^k(‖V‖, a) α(k) r^k for 0 < r < ∞ ([allard_3_4_2]), and
    Θ^k(‖V‖, a) α(k) V^{(a)}(β) = ∫_{B(0, 1) × G(n, k)} β(S) dC(x, S) for
    β ∈ K(G(n, k)) whenever V^{(a)} exists in the sense of 3.3
    ([allard_3_4_3]). The proofs follow blueprint al:3.4(1), with Allard
    2.6(2)(a)–(c) and blueprint new:weak_metric; in (3), cut-off functions
    replace the use of 2.6(2)(d) for the measures C ⌞ β. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology
  normedtype sequences realfun lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric FiniteCoordinates PartialFunctionUP MeasureUP MeasureBasic
  RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel BorelFunctionUP
  HilbertFormCompactness RealMetricBackground MetricClosedBalls
  CompactSupportFunctionUP MetricDensities EuclideanBallVolume
  EuclideanClosedBallCompact InnerMetricSeparability NormMetric
  BorelContinuousRegion.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures
  AllardWeakTopology AllardExtendedLimits AllardWeakConvergence AllardWeakMetric
  AllardBesicovitchMeasures AllardCountableDense AllardDisintegration
  AllardVarifoldBlowup.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Background.
Variable R : realType.

(** Source for [tangent_sub_continuous]: the difference of continuous
    real valued functions is continuous. Supporting lemma. *)
Lemma tangent_sub_continuous (X : topologicalType) (u v : X -> R) :
  continuous (u : X -> real_line_metric R) ->
  continuous (v : X -> real_line_metric R) ->
  continuous ((fun z => v z - u z) : X -> real_line_metric R).
Proof.
move=> hu hv z.
apply: (@continuousD R R^o X v (fun z => - u z) z); first exact: hv.
have e : (fun z => - u z) = (fun z => -1 * u z).
  by apply: funext=> w; rewrite mulN1r.
rewrite e.
by apply: (@continuousM R X (fun _ => -1) u z); [exact: cvg_cst|exact: hu].
Qed.

(** Source for [tangent_mul_continuous]: the product of continuous real
    valued functions is continuous. Supporting lemma. *)
Lemma tangent_mul_continuous (X : topologicalType) (u v : X -> R) :
  continuous (u : X -> real_line_metric R) ->
  continuous (v : X -> real_line_metric R) ->
  continuous ((fun z => u z * v z) : X -> real_line_metric R).
Proof.
by move=> hu hv z; apply: (@continuousM R X u v z); [exact: hu|exact: hv].
Qed.

(** Source for [tangent_bernoulli]: Bernoulli's inequality
    1 - m e ≤ (1 - e)^m for 0 ≤ e ≤ 1. Supporting lemma. *)
Lemma tangent_bernoulli (e : R) (m : nat) :
  0 <= e <= 1 -> 1 - m%:R * e <= (1 - e) ^+ m.
Proof.
elim: m=> [|m ih] he; first by rewrite mul0r subr0 expr0.
case/andP: (he)=> he0 he1.
have h1 := ih he.
have h2 : 0 <= 1 - e by rewrite subr_ge0.
rewrite exprS; apply: le_trans (ler_wpM2l h2 h1).
rewrite -natr1 mulrDl mul1r mulrBr mulr1 mulrBl mul1r.
have h3 : 0 <= e * (m%:R * e) by rewrite !mulr_ge0.
by lra.
Qed.

End Background.

Section CutOff.
Variable R : realType.
Variable X : metricType R.
Local Notation d := (@mdist R X).

(** Source for [tangent_cutoff]: supporting the proof of Allard 3.4(3):
    the function inf {1, sup {0, (1 - |x - c|) / e}}, equal to 1 on
    B(c, 1 - e) and to 0 off the open ball of radius 1 about c.
    Definition. *)
Definition tangent_cutoff (c : X) (e : R) (x : X) : R :=
  Order.min 1 (Order.max 0 ((1 - d c x) / e)).

(** Source for [tangent_cutoff_bounds]: the cut-off function has values
    in [0, 1]. Supporting lemma. *)
Lemma tangent_cutoff_bounds (c : X) (e : R) (x : X) :
  0 <= tangent_cutoff c e x <= 1.
Proof.
rewrite /tangent_cutoff allard_clampE; set t := (1 - _) / e.
by case: (leP t 0)=> h0; case: (leP t 1)=> h1; apply/andP; split; lra.
Qed.

(** Source for [tangent_cutoff_one]: the cut-off function equals 1 on
    B(c, 1 - e). Supporting lemma. *)
Lemma tangent_cutoff_one (c : X) (e : R) (x : X) :
  0 < e -> d c x <= 1 - e -> tangent_cutoff c e x = 1.
Proof.
move=> he hx; have h : 1 <= (1 - d c x) / e.
  by rewrite ler_pdivlMr // mul1r; lra.
rewrite /tangent_cutoff allard_clampE.
by move: h; set t := (1 - _) / e=> h; case: (leP t 0)=> h0;
  case: (leP t 1)=> h1; lra.
Qed.

(** Source for [tangent_cutoff_zero]: the cut-off function equals 0 at
    the points x with |x - c| ≥ 1. Supporting lemma. *)
Lemma tangent_cutoff_zero (c : X) (e : R) (x : X) :
  0 < e -> 1 <= d c x -> tangent_cutoff c e x = 0.
Proof.
move=> he hx; have h : (1 - d c x) / e <= 0.
  by rewrite ler_pdivrMr // mul0r; lra.
rewrite /tangent_cutoff allard_clampE.
by move: h; set t := (1 - _) / e=> h; case: (leP t 0)=> h0; lra.
Qed.

(** Source for [tangent_cutoff_continuous]: the cut-off function is
    continuous, with Lipschitz constant 1 / e. Supporting lemma. *)
Lemma tangent_cutoff_continuous (c : X) (e : R) :
  0 < e -> continuous (tangent_cutoff c e : X -> R).
Proof.
move=> he x; apply/(@cvgrPdist_lt R R^o)=> eps heps.
apply/nbhs_ballP; exists (eps * e); first exact: mulr_gt0.
move=> y; rewrite ballEmdist /= => hxy.
apply: le_lt_trans (allard_clamp_lipschitz _ _) _.
have -> : (1 - d c x) / e - (1 - d c y) / e = (d c y - d c x) / e.
  by rewrite -mulrBl; congr (_ / _); lra.
rewrite normrM normfV (gtr0_norm he) ltr_pdivrMr //.
by apply: le_lt_trans hxy; rewrite distrC; exact: mdist_lipschitz.
Qed.

End CutOff.

Section Tangents.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation RnM := (inner_metric_space hBn).
Local Notation NX := (inner_norm_real_norm hBn).
Local Notation RNM := (real_norm_metric_space NX).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation KA := (@compactly_supported_continuous_functions R GA).
Local Notation KB := (@compactly_supported_continuous_functions R GB).
Local Notation cb x r := (metric_closed_ball (x : RnM) r).
Local Notation ob x r := [set y : RnM | mdist (x : RnM) y < r].
Local Notation alphak := (euclidean_unit_ball_volume R k).

(** Source for [varifold_allard_radon]: blueprint rem:2.6(2): a varifold
    is a Radon measure in the sense of Allard 2.6(2). Supporting lemma. *)
Lemma varifold_allard_radon (V : set GB -> \bar R) :
  is_varifold V -> is_allard_radon_measure V.
Proof. by move=> [hm hr]; exact: allard_2_6_2_federer_to_allard hm hr. Qed.

(** Source for [varifold_weight_allard_radon]: Allard 3.1, p. 430, with
    blueprint rem:2.6(2): ‖V‖ is a Radon measure in the sense of Allard
    2.6(2). Supporting lemma. *)
Lemma varifold_weight_allard_radon (V : set GB -> \bar R) :
  is_varifold V -> is_allard_radon_measure (varifold_weight V).
Proof.
by move=> /allard_3_1 [hm hr]; exact: allard_2_6_2_federer_to_allard hm hr.
Qed.

Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation WS := (allard_weak_space R GB).

(** Source for [tangent_cylinder]: blueprint proof of al:3.4(1)(a): the
    open sets U(0, j + 1) × G(n, k), j = 0, 1, …, which cover G_k(R^n).
    Definition. *)
Definition tangent_cylinder (j : nat) : set GB := pi @^-1` (ob 0 j.+1%:R).

(** Source for [tangent_cylinder_open]: U(0, j + 1) × G(n, k) is open.
    Supporting lemma. *)
Lemma tangent_cylinder_open (j : nat) : open (tangent_cylinder j).
Proof.
apply: open_comp; last exact: metric_open_ball_open.
by move=> z _; exact: (@grassmann_bundle_point_continuous R n k).
Qed.

(** Source for [tangent_cylinder_cover]: the sets U(0, j + 1) × G(n, k)
    cover G_k(R^n). Supporting lemma. *)
Lemma tangent_cylinder_cover :
  [set: GB] `<=` \bigcup_(U in [set U | exists j, U = tangent_cylinder j]) U.
Proof.
move=> z _; pose j := Num.bound (mdist (0 : RnM) z.1).
exists (tangent_cylinder j); first by exists j.
rewrite /tangent_cylinder /=.
apply: lt_trans (archi_boundP (mdist_ge0 _ _)) _.
by rewrite ltr_nat.
Qed.

Section Fixed.
Variables (V : set GB -> \bar R) (a : Rn).
Hypothesis hV : is_varifold V.
Hypothesis hup :
  (upper_metric_density k (varifold_weight V) (a : RnM) < +oo)%E.

(** Source for [tangent_bound]: blueprint proof of al:3.4(1)(a): a bound
    for the numbers ((μ_r ∘ τ_{-a})_# V)(U), 1 ≤ r < ∞, when such a bound
    exists; this is the function B of Allard 2.6(2)(a). Definition. *)
Definition tangent_bound (U : set GB) : R :=
  match pselect (exists b : R, 0 <= b /\ forall r, 1 <= r ->
    (varifold_blowup V a r U <= b%:E)%E) with
  | left h => projT1 (cid h)
  | right _ => 0
  end.

(** Source for [tangent_boundP]: blueprint proof of al:3.4(1)(a): if
    Θ^{*k}(‖V‖, a) < ∞, the blow-ups with r ≥ 1 are bounded on each set
    U(0, j + 1) × G(n, k) ([varifold_blowup_ball_bound]). Supporting
    lemma. *)
Lemma tangent_boundP (j : nat) :
  0 <= tangent_bound (tangent_cylinder j) /\
  forall r, 1 <= r -> (varifold_blowup V a r (tangent_cylinder j) <=
    (tangent_bound (tangent_cylinder j))%:E)%E.
Proof.
rewrite /tangent_bound; case: pselect=> [h|hn]; first exact: projT2 (cid h).
exfalso; apply: hn.
have [b [hb0 hb]] := varifold_blowup_ball_bound hV hup (ltr0Sn R j).
exists b; split=> // r hr1.
have hr : 0 < r := lt_le_trans ltr01 hr1.
apply: le_trans (hb r hr1).
have [hBm _] := allard_3_1 (varifold_blowup_varifold a hV hr).
change (varifold_weight (varifold_blowup V a r) (ob (0%R : RnM) j.+1%:R) <=
  varifold_weight (varifold_blowup V a r) (cb 0%R j.+1%:R))%E.
by apply: (measure_mono hBm)=> x /= h;
  rewrite /metric_closed_ball /=; exact: ltW.
Qed.

Let G : set (set GB) := [set U | exists j, U = tangent_cylinder j].
Let M : set (set GB -> \bar R) := [set nu | is_allard_radon_measure nu /\
  forall U, G U -> (nu U <= (tangent_bound U)%:E)%E].

(** Source for [tangent_blowup_bounded]: blueprint proof of al:3.4(1)(a):
    the blow-ups with r ≥ 1 belong to the set of Radon measures of Allard
    2.6(2)(a) defined by the bounds above. Supporting lemma. *)
Lemma tangent_blowup_bounded (r : R) : 1 <= r -> M (varifold_blowup V a r).
Proof.
move=> hr1; split.
- exact: varifold_allard_radon
    (varifold_blowup_varifold a hV (lt_le_trans ltr01 hr1)).
- by move=> U [j ->]; exact: (tangent_boundP j).2 r hr1.
Qed.

(** Source for [tangent_bounded]: blueprint proof of al:3.4(1)(a): every
    member of VarTan(V, a) satisfies the same bounds, by Allard 2.6(2)(c)
    for open sets. Supporting lemma. *)
Lemma tangent_bounded (C : set GB -> \bar R) : varifold_tangents V a C -> M C.
Proof.
move=> /(varifold_tangents_blowup a C hV) [hC [ri [hri hinf hcv]]]; split.
  exact: varifold_allard_radon hC.
move=> U [j ->].
have [Q [hQc hQd]] := @grassmann_bundle_separable R n k.
have hlcB := @grassmann_bundle_locally_compact R n k.
have hBi i := varifold_allard_radon (varifold_blowup_varifold a hV (hri i)).
have [hopen _] :=
  (allard_2_6_2_c hQc hQd hlcB hBi (varifold_allard_radon hC)).1 hcv.
apply: le_trans (hopen _ (@tangent_cylinder_open j)) _.
apply: limn_einf_le_frequently=> N.
have /cvgryPge /(_ 1) [N1 _ hN1] := hinf.
exists (maxn N N1); first exact: leq_maxl.
exact: (tangent_boundP j).2 _ (hN1 _ (leq_maxr N N1)).
Qed.

(** Source for [allard_3_4_1]: Allard 3.4(1), p. 431, for M = U = R^n:
    if Θ^{*k}(‖V‖, a) < ∞, then VarTan(V, a) is compact and nonempty. The
    blow-ups with r ≥ 1 lie in a set of Radon measures which is weakly
    compact by Allard 2.6(2)(a) and metrised by blueprint new:weak_metric. A
    subsequence of the blow-ups with r = 1, 2, … converges, which gives a
    member of VarTan(V, a). A member of that compact set each of whose
    neighbourhoods meets VarTan(V, a) belongs to VarTan(V, a), by a diagonal
    choice of blow-ups; hence VarTan(V, a) is compact. Direct
    formalisation. *)
Theorem allard_3_4_1 :
  compact (varifold_tangents V a : set WS) /\ varifold_tangents V a !=set0.
Proof.
have [Q [hQc hQd]] := @grassmann_bundle_separable R n k.
have hlcB := @grassmann_bundle_locally_compact R n k.
have hGo U : G U -> open U by move=> [j ->]; exact: (@tangent_cylinder_open j).
have hGc : [set: GB] `<=` \bigcup_(U in G) U := tangent_cylinder_cover.
have hB0 U : G U -> 0 <= tangent_bound U.
  by move=> [j ->]; exact: (tangent_boundP j).1.
have [l [Dd [d [hDK hDl hl01 happ hd]]]] :=
  new_countable_dense_enumeration hQc hQd hlcB.
have [hmet htri htop hseq] := new_weak_metric hQc hQd hlcB hDK hDl hl01 happ
  hd hGo hGc hB0 (erefl M).
pose rho := allard_weak_metric d.
have hMvar nu : M nu -> is_varifold nu.
  move=> [hnu _].
  by have [hm hr] := allard_2_6_2_allard_to_federer hQc hQd hlcB hnu.
have hball mu e : M mu -> 0 < e -> exists2 W : set WS, nbhs (mu : WS) W &
    forall nu, M nu -> W nu -> rho mu nu < e.
  move=> hmu he.
  have [W hW hWV] := (htop mu [set nu | rho mu nu < e] hmu).2
    (ex_intro2 _ _ e he (fun nu _ h => h)).
  by exists W=> // nu hnu hWnu; exact: hWV nu (conj hnu hWnu).
have hnb mu (W : set WS) : M mu -> nbhs (mu : WS) W ->
    exists2 e, 0 < e & forall nu, M nu -> rho mu nu < e -> W nu.
  by move=> hmu hW; apply: (htop mu W hmu).1; exists W=> // nu [_ h].
have hclos mu : M mu ->
    (forall W : set WS, nbhs (mu : WS) W ->
      varifold_tangents V a `&` W !=set0) -> varifold_tangents V a mu.
  move=> hmu hcl.
  have hstep j : exists s : R, [/\ j%:R <= s, 1 <= s &
      rho mu (varifold_blowup V a s) < 2 * j.+1%:R^-1].
    have hj : 0 < (j.+1%:R : R)^-1 by rewrite invr_gt0 ltr0Sn.
    have [W hW hWr] := hball mu _ hmu hj.
    have [C [hCt hCW]] := hcl W hW.
    have hCM := tangent_bounded hCt.
    have hrC := hWr C hCM hCW.
    have /(varifold_tangents_blowup a C hV) [hC [ri [hri hinf hcv]]] := hCt.
    have [W' hW' hWr'] := hball C _ hCM hj.
    have h1 : \forall i \near \oo, W' (varifold_blowup V a (ri i)) :=
      hcv W' hW'.
    have /cvgryPge /(_ (Num.max j%:R 1)) h2 := hinf.
    have [i [hi1 hi2]] : exists i, W' (varifold_blowup V a (ri i)) /\
        Num.max j%:R 1 <= ri i.
      case: h1=> N1 _ hN1; case: h2=> N2 _ hN2; exists (maxn N1 N2); split.
      - exact: hN1 _ (leq_maxl _ _).
      - exact: hN2 _ (leq_maxr _ _).
    have hj1 : j%:R <= ri i by apply: le_trans hi2; rewrite le_max lexx.
    have h11 : 1 <= ri i by apply: le_trans hi2; rewrite le_max lexx orbT.
    exists (ri i); split=> //.
    have hBM := tangent_blowup_bounded h11.
    apply: le_lt_trans (htri mu (varifold_blowup V a (ri i)) C hmu hBM hCM) _.
    have h3 := hWr' _ hBM hi1.
    by rewrite mulr_natl mulr2n; exact: ltrD.
  have [s hs] := choice hstep.
  apply/(varifold_tangents_blowup a mu hV); split; first exact: hMvar.
  exists s; split.
  - by move=> j; apply: lt_le_trans ltr01 _; have [] := hs j.
  - apply/cvgryPge=> A; apply: filterS (nbhs_infty_ger A)=> j hj.
    by apply: le_trans hj _; have [] := hs j.
  - move=> W hW.
    have [e he hWe] := hnb mu W hmu hW.
    have he3 : 0 < e / 2 by rewrite divr_gt0.
    have [n0 hn0] := allard_tent_radius_small he3.
    suff hev : \oo ((fun j => varifold_blowup V a (s j)) @^-1` W) by exact: hev.
    apply: (filterS _ (nbhs_infty_ge n0))=> j hj.
    have [h1 h2 h3] := hs j.
    apply: hWe; first exact: tangent_blowup_bounded h2.
    apply: lt_le_trans h3 _.
    rewrite -ler_pdivlMl // mulrC.
    apply: le_trans hn0; rewrite /allard_tent_radius.
    by rewrite lef_pV2 ?posrE ?ltr0Sn // ler_nat ltnS.
split.
- have hcomp := @allard_2_6_2_a R GB Q hQc hQd hlcB G tangent_bound hGo hGc hB0.
  move=> F FF FA.
  have FM : F M by apply: filterS FA; exact: tangent_bounded.
  have [mu [hMmu hcl]] := hcomp F FF FM.
  exists mu; split=> //.
  by apply: hclos hMmu _ => W hW; exact: hcl _ _ FA hW.
- pose mu_ (i : nat) := varifold_blowup V a i.+1%:R.
  have hmu_ i : M (mu_ i) by apply: tangent_blowup_bounded; rewrite ler1n.
  have [phi [mu [hinc hMmu hcv]]] := hseq mu_ hmu_.
  have hphi j : (j <= phi j)%N.
    by elim: j=> [//|j ih]; exact: leq_ltn_trans ih (hinc j).
  exists mu; apply/(varifold_tangents_blowup a mu hV); split;
    first exact: hMvar.
  exists (fun i => (phi i).+1%:R); split.
  - by move=> i; rewrite ltr0Sn.
  - apply/cvgryPge=> A; apply: filterS (nbhs_infty_ger A)=> j hj.
    by apply: le_trans hj _; rewrite ler_nat; exact: leq_trans (hphi j) _.
  - exact: hcv.
Qed.

End Fixed.

(** Source for [allard_3_4_2]: Allard 3.4(2), p. 431, for M = U = R^n:
    if Θ^k(‖V‖, a) = θ ∈ R and C ∈ VarTan(V, a), then
    ‖C‖ B(0, r) = θ α(k) r^k for 0 < r < ∞. The weights of the blow-ups
    converge weakly to ‖C‖, and their values on B(0, s) converge to
    θ α(k) s^k; Allard 2.6(2)(c) gives
    θ α(k) r^k ≤ ‖C‖ B(0, r) ≤ ‖C‖ U(0, s) ≤ θ α(k) s^k for r < s. Direct
    formalisation. *)
Theorem allard_3_4_2 (V C : set GB -> \bar R) (a : Rn) (th r : R) :
  is_varifold V ->
  partial_function_graph
    (@metric_density R RNM k (varifold_weight V)) a th%:E ->
  varifold_tangents V a C -> 0 < r ->
  varifold_weight C (cb 0 r) = (th * (alphak * r ^+ k))%:E.
Proof.
move=> hV [hup hlo] /(varifold_tangents_blowup a C hV)
  [hC [ri [hri hinf hcv]]] hr.
have hBi i := varifold_blowup_varifold a hV (hri i).
have hw := varifold_weight_weak_cvg hBi hC hcv.
have [D [hDc hDd]] := finite_inner_metric_separable hBn hbn.
have hlc := @euclidean_metric_locally_compact R n.
have hWi i := varifold_weight_allard_radon (hBi i).
have hWC := varifold_weight_allard_radon hC.
have [hopen hcomp] := (allard_2_6_2_c hDc hDd hlc hWi hWC).1 hw.
have hlim s (hs : 0 < s) := varifold_blowup_density_cvg hV hri hinf hup hlo hs.
have [hCm hCr] := allard_3_1 hC.
apply/eqP; rewrite eq_le; apply/andP; split; last first.
  have := hcomp _ (@euclidean_closed_metric_ball_compact R n (0 : RnM) r).
  by rewrite (cvg_limn_einf_sup (hlim r hr)).2.
apply/lee_addgt0Pr=> e he.
have [s [hrs hse]] : exists s, r < s /\
    th * (alphak * s ^+ k) < th * (alphak * r ^+ k) + e.
  have hcont : (fun s : R => th * (alphak * s ^+ k)) x @[x --> r] -->
      th * (alphak * r ^+ k).
    apply: cvgM; first exact: cvg_cst.
    apply: cvgM; first exact: cvg_cst.
    exact: exprn_continuous.
  move/(@cvgrPdist_lt R R^o): hcont=> /(_ e he) /nbhs_ballP [d /= hd hball].
  exists (r + d / 2); split; first by rewrite ltrDl divr_gt0.
  have hb : ball r d (r + d / 2).
    rewrite /ball /= opprD addrA subrr sub0r normrN gtr0_norm ?divr_gt0 //.
    by rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
  by have := hball _ hb; rewrite /= ltr_distl=> /andP [h1 _]; lra.
have hs : 0 < s := lt_trans hr hrs.
apply: (@le_trans _ _ (varifold_weight C (ob (0 : RnM) s))).
  apply: (measure_mono hCm)=> x; rewrite /metric_closed_ball /= => h.
  exact: le_lt_trans h hrs.
apply: le_trans (hopen _ (metric_open_ball_open _ _)) _.
rewrite -EFinD; apply: limn_einf_le_frequently=> N.
have hev : \forall i \near \oo,
    (varifold_weight (varifold_blowup V a (ri i)) (cb 0%R s) <
      (th * (alphak * r ^+ k) + e)%:E)%E.
  apply: limn_esup_lt.
  by rewrite (cvg_limn_einf_sup (hlim s hs)).2 lte_fin.
case: hev=> M _ hM; exists (maxn N M); first exact: leq_maxl.
apply: le_trans (ltW (hM _ (leq_maxr N M))).
have [hBm _] := allard_3_1 (hBi (maxn N M)).
by apply: (measure_mono hBm)=> x /= h;
  rewrite /metric_closed_ball /=; exact: ltW.
Qed.

Local Notation KX := (@compactly_supported_continuous_functions R RnM).
Local Notation vbi := varifold_ball_integral.

Local Notation cut e := (@tangent_cutoff R RnM (0 : RnM) e).

(** Source for [tangent_cutoff_K]: the cut-off function about 0 belongs
    to K(R^n), its support lying in B(0, 1). Supporting lemma. *)
Lemma tangent_cutoff_K (e : R) : 0 < e -> KX (cut e).
Proof.
move=> he; split; first exact (@tangent_cutoff_continuous R RnM (0 : RnM) e he).
apply: (real_function_compact_support_in_closed_set (K := cb 0 1)).
- exact: euclidean_closed_metric_ball_compact.
- exact: metric_closed_ball_closed.
- move=> x hx; apply: tangent_cutoff_zero=> //.
  rewrite leNgt; apply/negP=> h; apply: hx.
  by rewrite /metric_closed_ball /=; exact: ltW.
Qed.

(** Source for [tangent_ball_integral_mono]: Federer 2.4.4:
    ∫_{B(x, r) × G(n, k)} u dW ≤ ∫_{B(x, r) × G(n, k)} v dW for continuous
    bounded functions u ≤ v. Supporting lemma. *)
Lemma tangent_ball_integral_mono (W : set GB -> \bar R) (u v : GB -> R)
    (cu cv : R) (x : RnM) (r : R) :
  is_varifold W ->
  continuous (u : GB -> real_line_metric R) -> (forall z, `|u z| <= cu) ->
  continuous (v : GB -> real_line_metric R) -> (forall z, `|v z| <= cv) ->
  (forall z, u z <= v z) -> vbi W x r u <= vbi W x r v.
Proof.
move=> hW hu hcu hv hcv huv.
have hd := tangent_sub_continuous hu hv.
have hcd z : `|v z - u z| <= cv + cu.
  by apply: le_trans (ler_normB _ _) _; exact: lerD.
have h0 := allard_ball_integral_ge0 hW x r hd hcd
  (fun z => ltac:(rewrite subr_ge0; exact: huv)).
by rewrite (allard_ball_integral_sub hW x r hv hcv hu hcu) subr_ge0 in h0.
Qed.

(** Source for [tangent_ball_cutoff_bound]: supporting the proof of
    Allard 3.4(3): for a varifold W, a continuous β with |β| ≤ c and the
    cut-off function f about 0,
    |∫_{B(0, 1) × G(n, k)} β(S) dW(x, S) - W(f(x) β(S))| ≤
    c (‖W‖ B(0, 1) - W(f ∘ π)). Supporting lemma. *)
Lemma tangent_ball_cutoff_bound (W : set GB -> \bar R) (beta : GA -> R)
    (c e : R) :
  is_varifold W -> continuous (beta : GA -> real_line_metric R) ->
  0 <= c -> (forall S, `|beta S| <= c) -> 0 < e ->
  `|vbi W 0 1 (fun z : GB => beta z.2) -
      radon_value W (fun z : GB => cut e z.1 * beta z.2)| <=
    c * (fine (varifold_weight W (cb 0 1)) -
      radon_value W (fun z : GB => cut e z.1)).
Proof.
move=> hW hb hc0 hc he.
set bl := (fun z : GB => beta z.2).
set fb := (fun z : GB => cut e z.1 * beta z.2).
set f := (fun z : GB => cut e z.1).
have hfc : continuous (f : GB -> real_line_metric R) :=
  (@varifold_lift_K R n k _ (tangent_cutoff_K he)).1.
have hblc : continuous (bl : GB -> real_line_metric R) :=
  @allard_lift_continuous R n k beta hb.
have hf01 z : 0 <= f z <= 1 := tangent_cutoff_bounds (0 : RnM) e z.1.
have hcf z : `|f z| <= 1 by rewrite ger0_norm; case/andP: (hf01 z).
have hcbl z : `|bl z| <= c := hc z.2.
have hfb : continuous (fb : GB -> real_line_metric R) :=
  tangent_mul_continuous hfc hblc.
have hcfb z : `|fb z| <= c.
  by rewrite /fb normrM -[c]mul1r; apply: ler_pM=> //; exact: (hcf z).
have hone : continuous ((fun _ : GB => 1 : R) : GB -> real_line_metric R).
  by move=> z; exact: cvg_cst.
have hc1 (z : GB) : `|(1 : R)| <= 1 by rewrite normr1.
have hcut (u : GB -> R) : (forall z : GB, ~ cb 0 1 z.1 -> u z = 0) ->
    vbi W 0 1 u = radon_value W u.
  move=> hu; rewrite /varifold_ball_integral; congr radon_value.
  by apply: funext=> z; case: (asboolP (cb 0 1 z.1))=> // h; rewrite hu.
have hf0 (z : GB) : ~ cb 0 1 z.1 -> f z = 0.
  move=> h; apply: tangent_cutoff_zero=> //.
  rewrite leNgt; apply/negP=> h'; apply: h.
  by rewrite /metric_closed_ball /=; exact: ltW.
have e1 : radon_value W fb = vbi W 0 1 fb.
  by rewrite hcut // => z h; rewrite /fb -/(f z) (hf0 z h) mul0r.
have e2 : radon_value W f = vbi W 0 1 f by rewrite hcut.
have e3 : fine (varifold_weight W (cb 0 1)) = vbi W 0 1 (fun _ => 1).
  by rewrite (allard_ball_integral_one hW).
rewrite e1 e2 e3.
pose h (z : GB) : R := bl z - fb z.
pose q (z : GB) : R := 1 - f z.
pose p (z : GB) : R := c * q z.
have hhc : continuous (h : GB -> real_line_metric R) :=
  tangent_sub_continuous hfb hblc.
have hqc : continuous (q : GB -> real_line_metric R) :=
  tangent_sub_continuous hfc hone.
have hpc : continuous (p : GB -> real_line_metric R) :=
  allard_scale_continuous (a := c) hqc.
have hq01 z : 0 <= q z <= 1.
  by rewrite /q subr_ge0 lerBlDr lerDl andbC; exact: (hf01 z).
have hcq z : `|q z| <= 1 by rewrite ger0_norm; case/andP: (hq01 z).
have hcp z : `|p z| <= c.
  rewrite /p normrM (ger0_norm hc0) -[X in _ <= X]mulr1.
  by apply: ler_wpM2l.
have hch z : `|h z| <= c + c.
  by apply: le_trans (ler_normB _ _) _; exact: lerD.
have hle z : `|h z| <= p z.
  have -> : h z = q z * bl z by rewrite /h /q /fb -/(f z) -/(bl z) mulrBl mul1r.
  case/andP: (hq01 z)=> hq0 _.
  by rewrite normrM (ger0_norm hq0) /p mulrC; apply: ler_wpM2r.
have e4 : vbi W 0 1 bl - vbi W 0 1 fb = vbi W 0 1 h.
  by rewrite -(allard_ball_integral_sub hW 0 1 hblc hcbl hfb hcfb).
have e5 : c * (vbi W 0 1 (fun _ => 1) - vbi W 0 1 f) = vbi W 0 1 p.
  rewrite -(allard_ball_integral_sub hW 0 1 hone hc1 hfc hcf).
  by rewrite -(allard_ball_integral_scale hW c 0 1 hqc hcq).
rewrite e4 e5 ler_norml; apply/andP; split.
- have hnp := allard_scale_continuous (a := -1) hpc.
  have hcnp z : `|-1 * p z| <= c by rewrite mulN1r normrN.
  rewrite -mulN1r -(allard_ball_integral_scale hW (-1) 0 1 hpc hcp).
  apply: (tangent_ball_integral_mono (0 : RnM) 1 hW hnp hcnp hhc hch)=> z.
  by rewrite mulN1r; have := hle z; rewrite ler_norml=> /andP [].
- apply: (tangent_ball_integral_mono (0 : RnM) 1 hW hhc hch hpc hcp)=> z.
  by have := hle z; rewrite ler_norml=> /andP [].
Qed.

(** Source for [varifold_blowup_ball_integral]: blueprint proof of
    al:3.4(1)(c), with Allard 3.2(2): for W = (μ_r ∘ τ_{-a})_# V,
    ∫_{B(0, 1) × G(n, k)} β(S) dW(x, S) =
    r^k ∫_{B(a, 1 / r) × G(n, k)} β(S) dV(x, S). Supporting lemma. *)
Lemma varifold_blowup_ball_integral (V : set GB -> \bar R) (a : Rn) (r c : R)
    (beta : GA -> R) :
  is_varifold V -> 0 < r -> continuous (beta : GA -> real_line_metric R) ->
  (forall S, `|beta S| <= c) ->
  vbi (varifold_blowup V a r) 0 1 (fun z : GB => beta z.2) =
    r ^+ k * vbi V a r^-1 (fun z : GB => beta z.2).
Proof.
move=> hV hr hb hc.
pose bl (z : GB) : R := beta z.2.
have hblc : continuous (bl : GB -> real_line_metric R) :=
  @allard_lift_continuous R n k beta hb.
have hcbl z : `|bl z| <= c := hc z.2.
have hex := allard_ball_integral_exists hV (a : RnM) r^-1 hblc hcbl.
pose alpha (z : GB) : R := if `[< cb 0 1 z.1 >] then bl z else 0.
have ha : is_borel_function (alpha : GB -> real_line_metric R).
  have e : alpha = (fun z : GB => if pselect ((pi @^-1` cb 0 1) z)
      then bl z else 0).
    apply: funext=> z; rewrite /alpha; case: pselect=> h.
    - by rewrite asboolT.
    - by rewrite asboolF.
  rewrite e; apply: borel_continuous_region_extension.
  - apply: (@allard_preimage_borel R n k).
    exact: closed_borel_set (@metric_closed_ball_closed R RnM (0 : RnM) 1).
  - by move=> z _; exact: hblc.
have hset := varifold_blowup_ball a 1 hr.
have hfun : (fun z : GB => alpha (r *: (z.1 - a), z.2)) =
    (fun z : GB => if `[< cb a r^-1 z.1 >] then bl z else 0).
  apply: funext=> z; rewrite /alpha /=.
  have -> : cb 0 1 (r *: (z.1 - a)) = cb a r^-1 z.1.
    by rewrite -[r^-1]div1r -hset.
  by [].
have hint := (varifold_blowup_integral a (vbi V a r^-1 bl)%:E hV hr ha).2.
rewrite hfun -EFinM in hint.
exact: radon_valueP (hint hex).
Qed.

(** Source for [allard_3_4_3_limit]: Allard 3.4(3), p. 431, for
    M = U = R^n and a single β ∈ K(G(n, k)): if Θ^k(‖V‖, a) = θ ∈ R,
    C ∈ VarTan(V, a), and the quotients of Allard 3.3 for β converge to L as
    r → 0+, then θ α(k) L = ∫_{B(0, 1) × G(n, k)} β(S) dC(x, S). For the
    blow-ups W_i the integrals over B(0, 1) × G(n, k) are the products of
    the quotients at 1 / r_i and ‖W_i‖ B(0, 1), and converge to θ α(k) L.
    By [tangent_ball_cutoff_bound] and 3.4(2), they differ from W_i(f β) in
    the limit, and the integral for C differs from C(f β), by at most
    c θ α(k) (1 - (1 - e)^k), where f is the cut-off function with
    parameter e; W_i(f β) → C(f β), and e → 0+. Direct formalisation. *)
Lemma allard_3_4_3_limit (V C : set GB -> \bar R) (a : Rn) (th L : R)
    (beta : GA -> R) :
  is_varifold V ->
  partial_function_graph
    (@metric_density R RNM k (varifold_weight V)) a th%:E ->
  varifold_tangents V a C -> KA beta ->
  varifold_quotient V a beta r @[r --> 0^'+] --> L ->
  th * alphak * L = vbi C 0 1 (fun z : GB => beta z.2).
Proof.
move=> hV hth hCt hbeta hL.
have [hup hlo] := hth.
have /(varifold_tangents_blowup a C hV) [hC [ri [hri hinf hcv]]] := hCt.
have hb := hbeta.1.
have [c0 hc0] := @allard_lift_bound R n k beta hbeta.
pose c := Num.max c0 0.
have hcge : 0 <= c by rewrite /c le_max lexx orbT.
have hc S : `|beta S| <= c.
  by apply: le_trans (hc0 ((0 : RnM), S)) _; rewrite /c le_max lexx.
pose bl (z : GB) : R := beta z.2.
have hblc : continuous (bl : GB -> real_line_metric R) :=
  @allard_lift_continuous R n k beta hb.
have hcbl z : `|bl z| <= c := hc z.2.
have hBi i := varifold_blowup_varifold a hV (hri i).
pose B i := varifold_blowup V a (ri i).
pose T := th * (alphak * 1 ^+ k).
have hwE := varifold_blowup_density_cvg hV hri hinf hup hlo ltr01.
have [hwfin hwR] := (fine_cvgP _ _).1 hwE.
have hCw : varifold_weight C (cb 0 1) = T%:E := allard_3_4_2 hV hth hCt ltr01.
have [hCm hCr] := allard_3_1 hC.
have hT0 : 0 <= T.
  by rewrite -lee_fin -hCw; exact: (measure_nonnegative hCm).
have hI i : vbi (B i) 0 1 bl = varifold_quotient V a beta (ri i)^-1 *
    fine (varifold_weight (B i) (cb 0 1)).
  rewrite /B (varifold_blowup_ball_integral a hV (hri i) hb hc).
  rewrite (varifold_blowup_ball_weight a 1 hV (hri i)) div1r.
  have hfinW := allard_ball_weight_finite hV (a : RnM) (ri i)^-1.
  rewrite fineM // /varifold_quotient /=.
  set w := fine (varifold_weight V (cb a (ri i)^-1)).
  set J := vbi V a (ri i)^-1 _.
  case: (eqVneq w 0)=> [hw0|hw0]; last by rewrite mulrCA divfK.
  have hJ : J = 0.
    have := allard_ball_integral_bound hV (c := c) (e := c) hblc hcbl
      (fun (z : GB) (_ : cb a (ri i)^-1 z.1) => hcbl z).
    by rewrite -/w hw0 mulr0 normr_le0=> /eqP.
  by rewrite hJ hw0 !mulr0.
have hq : (fun i => varifold_quotient V a beta (ri i)^-1) @ \oo --> L.
  apply: ((cvg_at_rightP _ _ _).1 hL (fun i => (ri i)^-1)); split.
  - by move=> i; rewrite invr_gt0.
  - have h0 : \forall i \near \oo, 0 < ri i by apply: nearW.
    exact/(gtr0_cvgV0 h0).
have hIlim : (fun i => vbi (B i) 0 1 bl) @ \oo --> L * T.
  have -> : (fun i => vbi (B i) 0 1 bl) = (fun i =>
      varifold_quotient V a beta (ri i)^-1 *
        fine (varifold_weight (B i) (cb 0 1))).
    by apply: funext=> i; exact: hI i.
  exact: cvgM hq hwR.
have hcvg := (allard_2_6_2_b _ _).1 hcv.
have hmain e : 0 < e < 1 ->
    `|L * T - vbi C 0 1 bl| <= 2 * (c * (T * (k%:R * e))).
  move=> /andP [he0 he1].
  pose g (z : GB) : R := cut e z.1 * beta z.2.
  pose fl (z : GB) : R := cut e z.1.
  have hflK : KB fl := @varifold_lift_K R n k _ (tangent_cutoff_K he0).
  have hgK : KB g.
    split; first exact: (tangent_mul_continuous hflK.1 hblc).
    apply: (real_function_compact_support_in_closed_set
      (K := real_function_support fl) hflK.2
      (@real_function_support_closed R GB fl)).
    by move=> z hz; rewrite /g -/(fl z)
      (real_function_zero_off_support hz) mul0r.
  have hg := hcvg g hgK.
  have hfl := hcvg fl hflK.
  have h1 : `|L * T - radon_value C g| <= c * (T - radon_value C fl).
    have hu : (fun i => vbi (B i) 0 1 bl - radon_value (B i) g) @ \oo -->
        L * T - radon_value C g.
      by apply: (@cvgB R R^o); [exact: hIlim|exact: hg].
    have hun : (fun i => - (vbi (B i) 0 1 bl - radon_value (B i) g)) @ \oo -->
        - (L * T - radon_value C g).
      exact: (@cvgN R R^o _ _ _ _ _ hu).
    have hv : (fun i => c * (fine (varifold_weight (B i) (cb 0 1)) -
        radon_value (B i) fl)) @ \oo --> c * (T - radon_value C fl).
      apply: cvgM; first exact: cvg_cst.
      by apply: (@cvgB R R^o); [exact: hwR|exact: hfl].
    have hbd i := tangent_ball_cutoff_bound (hBi i) hb hcge hc he0.
    rewrite ler_norml; apply/andP; split.
    - rewrite lerNl; apply: (ler_cvg_to hun hv); apply: nearW=> i.
      by have := hbd i; rewrite ler_norml lerNl=> /andP [].
    - apply: (ler_cvg_to hu hv); apply: nearW=> i.
      by have := hbd i; rewrite ler_norml=> /andP [].
  have h2 : `|vbi C 0 1 bl - radon_value C g| <= c * (T - radon_value C fl).
    by have := tangent_ball_cutoff_bound hC hb hcge hc he0; rewrite hCw.
  have h3 : T * (1 - e) ^+ k <= radon_value C fl.
    have he' : 0 < 1 - e by rewrite subr_gt0.
    have hCw' := allard_3_4_2 hV hth hCt he'.
    have hA : measure_measurable C (pi @^-1` cb 0 (1 - e)).
      apply: (borel_regular_borel_measurable (varifold_measure hC)
        (radon_borel_regular (varifold_measure hC) (varifold_radon hC))).
      apply: (@allard_preimage_borel R n k).
      exact: closed_borel_set
        (@metric_closed_ball_closed R RnM (0 : RnM) (1 - e)).
    have := radon_value_ge_measure (varifold_measure hC) (varifold_radon hC)
      hflK hA ler01
      (fun (z : GB) (hz : (pi @^-1` cb 0 (1 - e)) z) =>
        ltac:(by rewrite /fl (tangent_cutoff_one he0 hz)))
      (fun z : GB => (andP (tangent_cutoff_bounds (0 : RnM) e z.1)).1).
    rewrite mul1e.
    change (C (pi @^-1` cb 0 (1 - e))) with
      (varifold_weight C (cb 0 (1 - e))).
    by rewrite hCw' lee_fin /T expr1n mulr1 mulrA.
  have h4 : T - radon_value C fl <= T * (k%:R * e).
    have hbern := @tangent_bernoulli R e k
      (introT andP (conj (ltW he0) (ltW he1))).
    have := ler_wpM2l hT0 hbern.
    by rewrite mulrBr mulr1; lra.
  have h5 : c * (T - radon_value C fl) <= c * (T * (k%:R * e)).
    exact: ler_wpM2l.
  have -> : L * T - vbi C 0 1 bl =
      (L * T - radon_value C g) - (vbi C 0 1 bl - radon_value C g).
    by rewrite opprB addrA subrK.
  apply: le_trans (ler_normB _ _) _.
  by rewrite mulr_natl mulr2n; apply: lerD; [exact: le_trans h1 h5|
    exact: le_trans h2 h5].
suff heq : L * T = vbi C 0 1 bl.
  by rewrite -/bl -heq /T expr1n mulr1 mulrC.
apply/eqP; rewrite -subr_eq0 -normr_le0; apply/ler_addgt0Pr=> e he.
rewrite add0r.
pose K := 2 * (c * (T * k%:R)).
have hK : 0 <= K.
  by rewrite /K mulr_ge0 // mulr_ge0 // mulr_ge0 // ler0n.
pose e' := Num.min (2^-1) (e / (K + 1)).
have he'0 : 0 < e'.
  by rewrite /e' lt_min invr_gt0 ltr0n /= divr_gt0 // ltr_wpDl.
have he'1 : e' < 1.
  rewrite /e'; apply: le_lt_trans (_ : _ <= 2^-1) _;
    first by rewrite ge_min lexx.
  by rewrite invf_lt1 ?ltr0n // ltr1n.
apply: le_trans (hmain e' (introT andP (conj he'0 he'1))) _.
have -> : 2 * (c * (T * (k%:R * e'))) = K * e' by rewrite /K !mulrA.
apply: le_trans (_ : K * (e / (K + 1)) <= _).
  by apply: ler_wpM2l=> //; rewrite /e' ge_min lexx orbT.
rewrite mulrA ler_pdivrMr ?ltr_wpDl // mulrC.
by apply: ler_wpM2l; [exact: ltW|rewrite lerDl].
Qed.

(** Source for [allard_3_4_3]: Allard 3.4(3), p. 431, for M = U = R^n:
    if Θ^k(‖V‖, a) = θ ∈ R, C ∈ VarTan(V, a), and V^{(a)}(γ) exists in the
    sense of Allard 3.3 for every γ ∈ K(G(n, k)), then
    θ α(k) V^{(a)}(β) = ∫_{B(0, 1) × G(n, k)} β(S) dC(x, S) for
    β ∈ K(G(n, k)). Direct formalisation. *)
Theorem allard_3_4_3 (V C : set GB -> \bar R) (a : Rn) (th : R) :
  is_varifold V ->
  partial_function_graph
    (@metric_density R RNM k (varifold_weight V)) a th%:E ->
  varifold_tangents V a C ->
  (forall gamma, KA gamma ->
    cvg (varifold_quotient V a gamma r @[r --> 0^'+])) ->
  forall beta, KA beta ->
    th * alphak * varifold_disintegration V a beta =
      vbi C 0 1 (fun z : GB => beta z.2).
Proof.
move=> hV hth hC hcv beta hb.
exact: allard_3_4_3_limit hV hth hC hb (hcv beta hb).
Qed.

End Tangents.

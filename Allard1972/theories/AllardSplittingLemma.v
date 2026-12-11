(** Allard (1972), 6.1, p. 456. The splitting lemma. Suppose ν ≥ 1,
    1 ≤ μ, 0 < ξ < 1, 1 < M, 0 < R, T ∈ G(n, k), Y is a finite subset of
    R^n with at least two and at most ν + 1 elements, W is an open set
    containing {x : dist(x, Y) ≤ R}, V ∈ V_k(W), ||δV|| is a Radon measure
    on W, and the hypotheses (3)–(6) of 6.1 hold. Then Θ^k(||V||, y) is a
    real number θ(y) for y ∈ Y, and there are V_1, V_2 ∈ V_k(W) with Radon
    first variation and a partition of Y into Y_0, Y_1, Y_2 satisfying
    (7)–(12) of 6.1.
    The statement follows the blueprint (lemma al:6.1 and remark rem:6.1),
    which differs from Allard as follows: W is an open set containing the
    closed R neighbourhood of Y instead of R^n; ||δV|| is assumed to be a
    Radon measure on W; Y has at least two elements; (9) carries ||V_j||
    on the right instead of ||V||.
    Divergences of form: the integrals in (6) and (10) are Federer's upper
    integrals ([allard_tilt_integral]), which agree with the integrals for
    the continuous nonnegative integrand ||S − T||; Θ^k(||V||, y) is
    represented by the function θ through the graph of the density; the
    partition is stated by fset identities; (12) is an inequality in
    [0, ∞] with A = {x : dist(x, Y) ≤ R} and A_j = {x : dist(x, Y_j) ≤ M diam Y};
    the conclusions (9)–(11) are collected in [allard_6_1_estimates].
    The result is conditional on blueprint lemma new:mono
    ([allard_new_mono_statement]) and on Allard 4.10(2)
    ([allard_4_10_2_statement]), which enter as hypotheses. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom RealMetricBackground MetricClosedBalls MetricSubsetBackground EuclideanClosedBallCompact
  EuclideanBallVolume MetricDensities MeasureUP MeasureBasic MeasureRestriction
  MeasurePushforward PartialFunctionUP RealExponentialUP RealExponentialSealed
  RealExponentialLaws IsotropyGroupTopology TopologicalBorel BorelRegularMeasureUP
  RadonBorelRegularity NormMetricScaleContinuity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardFiniteSetGeometry AllardMonotonicityLemmaStatement
  AllardSliceVariationStatement AllardOrthogonalComplement AllardLocalVarifoldRestriction
  AllardSplittingFunction AllardSplittingLocal AllardSplittingDensity AllardSplittingPiece
  AllardSplittingLevel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [allard_real_sum_const]: Σ_{q ∈ s} c = (size s) c.
    Supporting lemma. *)
Lemma allard_real_sum_const (R : realType) (I : Type) (s : seq I) (c : R) :
  \sum_(q <- s) c = (size s)%:R * c.
Proof.
elim: s=> [|q s IH]; first by rewrite big_nil mul0r.
by rewrite big_cons IH /= -addn1 natrD mulrDl mul1r addrC.
Qed.

Section AllardSplittingTwelve.
Variables (R : realType) (n k : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation exp := (@RealExponential.exponential R).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation laws := (@RealExponential.laws R).
Local Notation diam := (@allard_finite_diameter R X).
Local Notation nbhd := (@allard_finite_neighbourhood R X).
Variable W : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` W)).
Local Notation inc := (set_val : L -> GB).
Local Notation ambient V := (@allard_local_to_ambient R n k W V).
Local Notation weight V := (varifold_weight (ambient V)).
Local Notation local V := (@allard_local_varifold R n k W V).

(** Source for [allard_6_1_twelve]: the last paragraph of the proof of
    Allard 6.1, p. 458, display (12), with η = M diam Y. Supporting
    result. *)
Lemma allard_6_1_twelve (V V1 V2 : set L -> \bar R) (Y Y0 Y1 Y2 : {fset X})
    (theta : X -> R) (nu : nat) (xi M Rad : R) (yt : X) :
  local V -> local V1 -> local V2 ->
  0 < Rad -> 1 < M -> 0 < diam Y -> (M + 1) * diam Y <= Rad -> yt \in Y ->
  (#|` Y| <= nu.+1)%N -> (Y0 `<=` Y)%fset -> (Y1 `<=` Y)%fset -> (Y2 `<=` Y)%fset ->
  (forall B, (V1 B + V2 B <= V B)%E) ->
  (forall y r, y \in Y -> 0 < r -> r <= Rad ->
    weight V (Ball y r) = (fine (weight V (Ball y r)))%:E) ->
  (forall y r s, y \in Y -> 0 < r -> r <= s -> s <= Rad ->
    (r ^+ k)^-1 * fine (weight V (Ball y r)) <=
      (s ^+ k)^-1 * fine (weight V (Ball y s)) * exp xi) ->
  (forall y, y \in Y0 ->
    ((M * theta y * alpha * (M * diam Y) ^+ k)%:E < weight V (Ball y (M * diam Y)))%E) ->
  ((\sum_(y <- Y0) theta y)%:E +
    ((alpha * (M * diam Y) ^+ k)^-1)%:E * weight V1 (nbhd Y1 (M * diam Y)) +
    ((alpha * (M * diam Y) ^+ k)^-1)%:E * weight V2 (nbhd Y2 (M * diam Y)) <=
   ((((1 + M^-1) ^+ k + nu.+1%:R / M) * exp xi) / (alpha * Rad ^+ k))%:E *
     weight V (nbhd Y Rad))%E.
Proof.
move=> [measure_V _] [measure_V1 _] [measure_V2 _] Rad0 M1 d0 dR ytY card sub0 sub1 sub2
  split_V finite mono hY0.
set d := diam Y; set eta := M * d.
have weight_measure Z : is_measure Z -> is_measure (weight Z).
  by move=> hZ; apply: measure_pushforward_is_measure; exact: measure_pushforward_is_measure.
have alpha0 : 0 < alpha := (euclidean_unit_ball_volumeE R k).2.
have M0 : 0 < M by apply: lt_trans M1.
have eta0 : 0 < eta by rewrite mulr_gt0.
have etaR : eta <= Rad.
  apply: le_trans dR; rewrite /eta; apply: ler_wpM2r; first exact: ltW.
  by rewrite lerDl.
have exp0 : 0 < exp xi := real_exponential_positive laws xi.
have Rk0 : 0 < Rad ^+ k by rewrite exprn_gt0.
have etak0 : 0 < eta ^+ k by rewrite exprn_gt0.
pose cA := (((1 + M^-1) ^+ k + nu.+1%:R / M) * exp xi) / (alpha * Rad ^+ k).
have cA0 : 0 < cA.
  rewrite /cA divr_gt0 ?mulr_gt0 // addr_gt0 ?divr_gt0 ?exprn_gt0 ?ltr0n //.
  by rewrite addr_gt0 ?invr_gt0.
have [Ainf|Afin] := eqVneq (weight V (nbhd Y Rad)) +oo%E.
  by rewrite Ainf gt0_muley ?lte_fin // leey.
pose wA := fine (weight V (nbhd Y Rad)).
have AE : weight V (nbhd Y Rad) = wA%:E.
  rewrite /wA fineK // ge0_fin_numE ?ltey //.
  exact: measure_nonnegative (weight_measure _ measure_V) _.
have wy_le y : y \in Y -> fine (weight V (Ball y Rad)) <= wA.
  move=> yY; rewrite -lee_fin -(finite y Rad yY Rad0 (lexx _)) -AE.
  apply: (measure_mono (weight_measure _ measure_V)).
  exact: allard_finite_neighbourhood_ball.
pose c0 := exp xi / (M * alpha * Rad ^+ k).
have theta_le y : y \in Y0 -> theta y <= c0 * wA.
  move=> y0; have yY := fsubsetP sub0 y y0.
  have h := hY0 y y0.
  rewrite (finite y eta yY eta0 etaR) lte_fin in h.
  have m := mono y eta Rad yY eta0 etaR (lexx _).
  have wle := wy_le y yY.
  have p0 : 0 < M * alpha * eta ^+ k by rewrite !mulr_gt0.
  rewrite -(ler_pM2l p0).
  apply: le_trans (_ : _ <= fine (weight V (Ball y eta))) _.
    by apply: ltW; apply: le_lt_trans h; rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
  have m' : (eta ^+ k)^-1 * fine (weight V (Ball y eta)) <= (Rad ^+ k)^-1 * wA * exp xi.
    apply: le_trans m _; apply: ler_wpM2r; first exact: ltW.
    by apply: ler_wpM2l; [rewrite invr_ge0 ltW | exact: wle].
  have := ler_wpM2l (ltW etak0) m'.
  rewrite mulrA mulfV ?gt_eqF // mul1r=> /le_trans; apply.
  rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite /c0; field.
  by rewrite !gt_eqF.
have wA0 : 0 <= wA.
  by rewrite /wA fine_ge0 //; exact: measure_nonnegative (weight_measure _ measure_V) _.
have c00 : 0 <= c0 by rewrite /c0 divr_ge0 ?ltW // !mulr_gt0.
have sum_le : \sum_(y <- Y0) theta y <= nu.+1%:R * (c0 * wA).
  rewrite big_seq; apply: le_trans (ler_sum _ theta_le) _.
  rewrite -big_seq allard_real_sum_const; apply: ler_wpM2r; first exact: mulr_ge0.
  by rewrite ler_nat; apply: leq_trans (fsubset_leq_card sub0) card.
set rt := eta + d.
have rt0 : 0 < rt by rewrite /rt addr_gt0.
have rtR : rt <= Rad by apply: le_trans dR; rewrite /rt /eta mulrDl mul1r.
have rtE : rt = (1 + M^-1) * eta by rewrite /rt /eta; field; rewrite gt_eqF.
have x0 Z A : is_measure Z -> (0 <= weight Z A)%E.
  by move=> hZ; exact: measure_nonnegative (weight_measure _ hZ) A.
have split_t : (weight V1 (nbhd Y1 eta) + weight V2 (nbhd Y2 eta) <=
    weight V (Ball yt rt))%E.
  apply: le_trans (split_V (inc @^-1` (pi @^-1` Ball yt rt))).
  rewrite /varifold_weight /allard_local_to_ambient /measure_pushforward.
  apply: leeD.
  - apply: (measure_mono measure_V1)=> z hz.
    exact: (allard_finite_neighbourhood_subset sub1 ytY hz).
  - apply: (measure_mono measure_V2)=> z hz.
    exact: (allard_finite_neighbourhood_subset sub2 ytY hz).
rewrite (finite yt rt ytY rt0 rtR) in split_t.
set wt := fine (weight V (Ball yt rt)) in split_t.
set a1 := (alpha * eta ^+ k)^-1.
have a10 : 0 <= a1 by rewrite /a1 invr_ge0 ltW // mulr_gt0.
have wt_le : a1 * wt <= (1 + M^-1) ^+ k * exp xi / (alpha * Rad ^+ k) * wA.
  have m := mono yt rt Rad ytY rt0 rtR (lexx _).
  have m' : (rt ^+ k)^-1 * wt <= (Rad ^+ k)^-1 * wA * exp xi.
    apply: le_trans m _; apply: ler_wpM2r; first exact: ltW.
    by apply: ler_wpM2l; [rewrite invr_ge0 ltW | exact: wy_le].
  have M10 : 0 < 1 + M^-1 by rewrite addr_gt0 ?invr_gt0.
  have -> : a1 * wt = (alpha^-1 * (1 + M^-1) ^+ k) * ((rt ^+ k)^-1 * wt).
    by rewrite /a1 rtE /eta !exprMn; field; rewrite !gt_eqF ?exprn_gt0.
  apply: le_trans (ler_wpM2l _ m') _.
    by rewrite mulr_ge0 ?exprn_ge0 ?invr_ge0 ?ltW.
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; field; rewrite !gt_eqF ?exprn_gt0.
rewrite -addeA -ge0_muleDr ?x0 // AE.
apply: le_trans (leeD (lexx _) (lee_wpmul2l _ split_t)) _; first by rewrite lee_fin.
rewrite -EFinM -EFinD lee_fin; apply: le_trans (lerD sum_le wt_le) _.
rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite /c0 /cA; field.
by rewrite !gt_eqF ?exprn_gt0.
Qed.

End AllardSplittingTwelve.

Section AllardSplittingArithmetic.
Variable R : realType.
Implicit Types a b m t rho sigma : R.

(** Elementary inequalities used in the proof of 6.1. Supporting lemmas. *)
Local Lemma arith_below a b m t : - m <= a - b -> m < t - a -> b < t.
Proof. by lra. Qed.

Local Lemma arith_above a b m t : a - b <= m -> m < a - t -> t < b.
Proof. by lra. Qed.

Local Lemma arith_eps_below a rho sigma t : a <= rho -> rho + sigma < t -> sigma < t - a.
Proof. by lra. Qed.

Local Lemma arith_eps_above a rho sigma t :
  rho + 3 * sigma <= a -> t < rho + 2 * sigma -> sigma < a - t.
Proof. by lra. Qed.

Local Lemma arith_gap a rho sigma : a <= rho -> rho + 3 * sigma <= a -> 0 < sigma -> False.
Proof. by lra. Qed.

Local Lemma arith_opposite a t : - t < - a -> t < a -> False.
Proof. by lra. Qed.

End AllardSplittingArithmetic.

Section AllardSplittingLemma.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation G := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation exp := (@RealExponential.exponential R).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation laws := (@RealExponential.laws R).
Local Notation diam := (@allard_finite_diameter R X).
Local Notation nbhd := (@allard_finite_neighbourhood R X).
Local Notation Tp T := (orthogonal_projector_perp (set_val T : Hom E E)).
Variable W : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` W)).
Local Notation inc := (set_val : L -> GB).
Local Notation ambient V := (@allard_local_to_ambient R n k W V).
Local Notation weight V := (varifold_weight (ambient V)).
Local Notation variation V := (@allard_local_total_first_variation R n k W V).
Local Notation tilt := (@allard_tilt_integral R n k W).
Local Notation local V := (@allard_local_varifold R n k W V).
Local Notation radon V := (forall C : set X, compact C -> C `<=` W -> (variation V C < +oo)%E).
Local Notation sup V f r := (allard_superlevel_varifold V f r).

(** Source for [allard_level_set_open]: for continuous φ the set
    {(x, S) : φ(x) > r} is open in G_k(R^n). Supporting lemma. *)
Lemma allard_level_set_open (phi : X -> R) (r : R) :
  continuous (phi : X -> S) -> open [set z : GB | r < phi z.1].
Proof.
move=> continuous_phi.
have continuous_g : continuous (fun z : GB => (phi (pi z) : S)).
  move=> z.
  exact: (continuous_comp (@grassmann_bundle_point_continuous R n k z) (continuous_phi _)).
have -> : [set z : GB | r < phi z.1] =
    (fun z : GB => (phi (pi z) : S)) @^-1` [set s : S | r < (s : R)] by [].
apply: (continuousP _).1 continuous_g _ _.
exact: open_gt.
Qed.

(** Source for [allard_splitting_neg_continuous]: −f is continuous, f as
    in the proof of 6.1. Supporting lemma. *)
Lemma allard_splitting_neg_continuous (T : G) (a : E) :
  continuous ((fun x => - allard_splitting_function T a x) : X -> S).
Proof.
apply: (@metric_fixed_lipschitz_continuous R X S _ 1 ler01)=> x z.
rewrite real_line_metric_distanceE inner_metric_distanceE mul1r.
have [lip1 lip2] := @allard_splitting_lipschitz R n k T a x z.
apply: le_trans (le_trans _ lip1) lip2.
by rewrite -opprD normrN.
Qed.

(** Source for [allard_6_1_estimates]: the conclusions 6.1(9), (10) and
    (11) of Allard 6.1, p. 456, for one pair (V_j, Y_j), with η = M diam Y
    and the constants C9 = 2M(ν + 1)(exp ξ)(3νMμ)^{k+1} and
    C10 = M(exp ξ)(3νMμ)^k; θ(y) = Θ^k(||V||, y). Definition. *)
Definition allard_6_1_estimates (Vj : set L -> \bar R) (Yj : {fset X}) (T : G)
    (theta : X -> R) (eta xi C9 C10 : R) : Prop :=
  forall y, y \in Yj -> [/\
    forall r, 0 < r -> r < eta ->
      (eta%:E * variation Vj (Ball y r) <= (C9 * xi)%:E * weight Vj (Ball y r))%E,
    forall r, 0 < r -> r < eta ->
      (tilt Vj T (Ball y r) <= (C10 * xi)%:E * weight Vj (Ball y r))%E &
    partial_function_graph (metric_density k (weight Vj)) y (theta y)%:E].

(** Source for [allard_6_1_of_statements]: Allard 6.1, p. 456, in the form of the
    blueprint (lemma al:6.1, remark rem:6.1): the open set W contains the
    closed R neighbourhood of Y, ||δV|| is a Radon measure on W, Y has at
    least two elements, and (9) carries ||V_j|| on the right. Principal
    result, conditional on blueprint lemma new:mono and on Allard 4.10(2). *)
Theorem allard_6_1_of_statements (hmono : allard_new_mono_statement R n k)
    (h4102 : allard_4_10_2_statement R n k) (V : set L -> \bar R)
    (nu : nat) (mu xi M Rad : R) (T : G) (Y : {fset X}) :
  (1 <= k)%N -> (0 < nu)%N -> 1 <= mu -> 0 < xi < 1 -> 1 < M -> 0 < Rad ->
  open W -> nbhd Y Rad `<=` W -> local V -> radon V ->
  (2 <= #|` Y| <= nu.+1)%N ->
  (forall y z : X, y \in Y -> z \in Y -> N ((y : E) - z) <= mu * N (Tp T ((y : E) - z))) ->
  (M + 1) * diam Y <= Rad ->
  (forall y r, y \in Y -> 0 < r -> r < Rad ->
    (Rad%:E * variation V (Ball y r) <= xi%:E * weight V (Ball y r))%E) ->
  (forall y r, y \in Y -> 0 < r -> r < Rad ->
    (tilt V T (Ball y r) <= xi%:E * weight V (Ball y r))%E) ->
  let eta := M * diam Y in
  let C9 := 2 * M * nu.+1%:R * exp xi * (3 * nu%:R * M * mu) ^+ k.+1 in
  let C10 := M * exp xi * (3 * nu%:R * M * mu) ^+ k in
  exists theta : X -> R, exists V1 V2 : set L -> \bar R, exists Y0 Y1 Y2 : {fset X},
  [/\ forall y, y \in Y -> partial_function_graph (metric_density k (weight V)) y (theta y)%:E,
    [/\ local V1, radon V1, local V2 & radon V2],
    [/\ (Y0 `|` Y1 `|` Y2)%fset = Y, (Y0 `&` Y1)%fset = fset0, (Y0 `&` Y2)%fset = fset0 &
      (Y1 `&` Y2)%fset = fset0],
    [/\ forall B, (V1 B + V2 B <= V B)%E, (#|` Y1| <= nu)%N & (#|` Y2| <= nu)%N] &
    [/\ allard_6_1_estimates V1 Y1 T theta eta xi C9 C10,
      allard_6_1_estimates V2 Y2 T theta eta xi C9 C10 &
      ((\sum_(y <- Y0) theta y)%:E +
        ((alpha * eta ^+ k)^-1)%:E * weight V1 (nbhd Y1 eta) +
        ((alpha * eta ^+ k)^-1)%:E * weight V2 (nbhd Y2 eta) <=
       ((((1 + M^-1) ^+ k + nu.+1%:R / M) * exp xi) / (alpha * Rad ^+ k))%:E *
         weight V (nbhd Y Rad))%E]].
Proof.
move=> k1 nu0 mu1 /andP [xi0 xi1] M1 Rad0 open_W nbhd_W is_V radon_V /andP [card2 cardnu]
  hyp3 hyp4 hyp5 hyp6 eta C9 C10.
have [measure_V radon_measure_V] := is_V.
have d0 : 0 < diam Y := allard_finite_diameter_pos card2.
have M0 : 0 < M := lt_trans ltr01 M1.
have mu0 : 0 < mu := lt_le_trans ltr01 mu1.
have Yne : Y != fset0 by rewrite -cardfs_gt0; exact: leq_trans card2.
have [yt [zt [ytY ztY dE]]] := allard_finite_diameter_attained Yne.
have ytzt : yt != zt by apply/eqP=> e; move: d0; rewrite dE e mdistxx ltxx.
have ballR y : y \in Y -> Ball y Rad `<=` W.
  by move=> yY; apply: subset_trans nbhd_W; exact: allard_finite_neighbourhood_ball.
pose f := allard_splitting_function T yt.
have f_yt : f yt = 0 by rewrite /f /allard_splitting_function subrr linear0 inner_norm0.
have d_le : diam Y <= mu * f zt.
  rewrite dE inner_metric_distanceE -(inner_normN P) opprB.
  exact: hyp3 zt yt ztY ytY.
have fzt_le : f zt <= diam Y.
  rewrite dE inner_metric_distanceE -(inner_normN P) opprB.
  exact: allard_perp_norm_le.
have fzt0 : 0 < f zt by rewrite -(pmulr_rgt0 _ mu0); exact: lt_le_trans d0 d_le.
have nu1 : 1 <= nu%:R :> R by rewrite ler1n.
have nu3 : 1 <= 3 * nu%:R :> R by rewrite -natrM ler1n muln_gt0 nu0.
pose sigma := f zt / (3 * nu%:R).
have sigma0 : 0 < sigma by rewrite /sigma divr_gt0 // (lt_le_trans ltr01 nu3).
have fztE : f zt = 3 * nu%:R * sigma.
  by rewrite /sigma mulrCA mulfV ?mulr1 // gt_eqF // (lt_le_trans ltr01 nu3).
have sigma_d : sigma <= diam Y.
  by apply: le_trans fzt_le; rewrite fztE ler_peMl // ltW.
have d_R : diam Y < Rad.
  by apply: lt_le_trans hyp4; rewrite mulrDl mul1r ltrDr mulr_gt0.
have sigma_R : sigma < Rad := le_lt_trans sigma_d d_R.
have eta0 : 0 < eta := mulr_gt0 M0 d0.
have sigma_eta : sigma <= eta by apply: le_trans sigma_d _; rewrite /eta ler_peMl ?ltW.
have eta_R : eta < Rad by apply: lt_le_trans hyp4; rewrite /eta mulrDl mul1r ltrDl.
have h14 : eta <= 3 * nu%:R * M * mu * sigma.
  have -> : 3 * nu%:R * M * mu * sigma = M * (mu * (3 * nu%:R * sigma)) by ring.
  by rewrite -fztE /eta; apply: ler_wpM2l; [exact: ltW | exact: d_le].
have [i /andP [i1 inu] empty] :=
  allard_empty_interval nu0 sigma0 ytY ztY ytzt cardnu f_yt fztE.
set rho := 3 * (i.-1)%:R * sigma in empty.
have rho0 : 0 <= rho.
  by rewrite /rho; apply: mulr_ge0; [rewrite mulr_ge0 ?ler0n | exact: ltW].
have rho3 : rho + 3 * sigma = 3 * i%:R * sigma.
  have -> : (i%:R : R) = (i.-1)%:R + 1 by rewrite natr1 prednK.
  by rewrite /rho; ring.
have rho_fzt : rho + 3 * sigma <= f zt.
  rewrite rho3 fztE; apply: ler_wpM2r; first exact: ltW.
  by apply: ler_wpM2l; [rewrite ler0n | rewrite ler_nat].
have side y : y \in Y -> (f y <= rho) || (rho + 3 * sigma <= f y).
  move=> yY; have := empty y yY; rewrite -rho3=> none.
  rewrite leNgt orbC leNgt -negb_and; apply/negP=> h; apply: none.
  by move: h; rewrite andbC.
have dens y (yY : y \in Y) := allard_6_1_density hmono k1 open_W is_V radon_V Rad0
  (ballR y yY) (ltW xi0) (fun r r0 rR => hyp5 y r yY r0 rR).
have hex y : exists c : R, y \in Y ->
    partial_function_graph (metric_density k (weight V)) y c%:E /\
    forall s, 0 < s -> s <= Rad ->
      alpha * c <= (s ^+ k)^-1 * fine (weight V (Ball y s)) * exp xi.
  case: (boolP (y \in Y))=> [yY|nY]; last by exists 0.
  by have [_ [c hc] _] := dens y yY; exists c.
have [theta htheta] := choice hex.
have finite y r : y \in Y -> 0 < r -> r <= Rad ->
    weight V (Ball y r) = (fine (weight V (Ball y r)))%:E.
  by move=> yY r0 rR; have [h _ _] := dens y yY; exact: h.
have mono y r s : y \in Y -> 0 < r -> r <= s -> s <= Rad ->
    (r ^+ k)^-1 * fine (weight V (Ball y r)) <=
      (s ^+ k)^-1 * fine (weight V (Ball y s)) * exp xi.
  by move=> yY; have [_ _ h] := dens y yY; exact: h.
pose Y0 := [fset y in Y |
  ((M * theta y * alpha * eta ^+ k)%:E < weight V (Ball y eta))%E]%fset.
pose Y1 := [fset y in Y | (f y <= rho)%R && (y \notin Y0)]%fset.
pose Y2 := [fset y in Y | (rho + 3 * sigma <= f y)%R && (y \notin Y0)]%fset.
have memY0 y : (y \in Y0) =
    (y \in Y) && ((M * theta y * alpha * eta ^+ k)%:E < weight V (Ball y eta))%E.
  by rewrite in_fset.
have memY1 y : (y \in Y1) = [&& y \in Y, f y <= rho & y \notin Y0] by rewrite in_fset.
have memY2 y : (y \in Y2) = [&& y \in Y, rho + 3 * sigma <= f y & y \notin Y0].
  by rewrite in_fset.
have sub0 : (Y0 `<=` Y)%fset by apply/fsubsetP=> y; rewrite memY0=> /andP [].
have sub1 : (Y1 `<=` Y)%fset by apply/fsubsetP=> y; rewrite memY1=> /and3P [].
have sub2 : (Y2 `<=` Y)%fset by apply/fsubsetP=> y; rewrite memY2=> /and3P [].
have part : (Y0 `|` Y1 `|` Y2)%fset = Y.
  apply/fsetP=> y; rewrite !in_fsetU memY1 memY2.
  case: (boolP (y \in Y0))=> [y0|ny0]; first by rewrite /= (fsubsetP sub0 y y0).
  rewrite /= !andbT; case: (boolP (y \in Y))=> yY //=; exact: side.
have dis01 : (Y0 `&` Y1)%fset = fset0.
  by apply/fsetP=> y; rewrite in_fsetI memY1 in_fset0; case: (y \in Y0); rewrite /= ?andbF.
have dis02 : (Y0 `&` Y2)%fset = fset0.
  by apply/fsetP=> y; rewrite in_fsetI memY2 in_fset0; case: (y \in Y0); rewrite /= ?andbF.
have dis12 : (Y1 `&` Y2)%fset = fset0.
  apply/fsetP=> y; rewrite in_fsetI memY1 memY2 in_fset0.
  apply/negbTE/negP=> /andP [/and3P [_ h1 _] /and3P [_ h2 _]].
  exact: arith_gap h1 h2 sigma0.
have zt1 : zt \notin Y1.
  apply/negP; rewrite memY1=> /and3P [_ h _].
  exact: arith_gap h rho_fzt sigma0.
have yt2 : yt \notin Y2.
  apply/negP; rewrite memY2 f_yt=> /and3P [_ h _].
  exact: arith_gap rho0 h sigma0.
have card1 : (#|` Y1| <= nu)%N.
  have sub : (Y1 `<=` Y `\ zt)%fset.
    apply/fsubsetP=> y y1; rewrite in_fsetD1 (fsubsetP sub1 y y1) andbT.
    by apply/eqP=> e; move: zt1; rewrite -e y1.
  apply: leq_trans (fsubset_leq_card sub) _.
  by move: cardnu; rewrite (cardfsD1 zt) ztY add1n ltnS.
have card2' : (#|` Y2| <= nu)%N.
  have sub : (Y2 `<=` Y `\ yt)%fset.
    apply/fsubsetP=> y y2; rewrite in_fsetD1 (fsubsetP sub2 y y2) andbT.
    by apply/eqP=> e; move: yt2; rewrite -e y2.
  apply: leq_trans (fsubset_leq_card sub) _.
  by move: cardnu; rewrite (cardfsD1 yt) ytY add1n ltnS.
have card12 : (#|` Y1| + #|` Y2| <= nu.+1)%N.
  rewrite -cardfsUI dis12 cardfs0 addn0.
  apply: leq_trans _ cardnu; apply: fsubset_leq_card.
  by rewrite fsubUset sub1 sub2.
have inY y : y \in (Y1 `|` Y2)%fset -> y \in Y.
  by rewrite in_fsetU=> /orP [h|h]; [exact: (fsubsetP sub1) | exact: (fsubsetP sub2)].
have [t [t_in radon1 radon2 bound1 bound2]] :=
  @allard_6_1_level R n k W h4102 V T yt Y1 Y2 nu xi Rad eta sigma rho open_W is_V radon_V
    xi0 sigma0 sigma_R rho0 eta0 eta_R (fun y yY => ballR y (inY y yY)) card12
    (fun y r yY => hyp5 y r (inY y yY)) (fun y r yY => hyp6 y r (inY y yY)).
have /andP [t_lo t_hi] := t_in.
pose A1 := [set z : GB | (- t < - f z.1)%R].
pose A2 := [set z : GB | (t < f z.1)%R].
have continuous_f : continuous (f : X -> S) := @allard_splitting_continuous R n k T yt.
have continuous_negf := @allard_splitting_neg_continuous T yt.
have open_A1 : open A1 := @allard_level_set_open _ (- t) continuous_negf.
have open_A2 : open A2 := @allard_level_set_open _ t continuous_f.
pose V1 := measure_restrict V (inc @^-1` A1).
pose V2 := measure_restrict V (inc @^-1` A2).
have local1 : local V1 := allard_superlevel_local_varifold (- t) is_V continuous_negf.
have local2 : local V2 := allard_superlevel_local_varifold t is_V continuous_f.
have h7 B : (V1 B + V2 B <= V B)%E.
  apply: (@allard_local_restrict_sum R n k W V (inc @^-1` A1) (inc @^-1` A2) measure_V).
  - apply: (borel_regular_borel_measurable measure_V
      (radon_borel_regular measure_V radon_measure_V)).
    apply: open_borel_set.
    exact: (continuousP (inc : L -> GB)).1 (@set_type_val_continuous GB (pi @^-1` W)) A1
      open_A1.
  - by move=> z [h1 h2]; exact: arith_opposite h1 h2.
have weight_measure : is_measure (weight V).
  by apply: measure_pushforward_is_measure; exact: measure_pushforward_is_measure.
have exp1 : 1 <= exp xi.
  by rewrite -(real_exponential_zero laws) real_exponential_order ltW.
have q1 : 1 <= 3 * nu%:R * M * mu := mulr_ege1 (mulr_ege1 nu3 (ltW M1)) mu1.
have C10_1 : 1 <= C10 := mulr_ege1 (mulr_ege1 (ltW M1) exp1) (exprn_ege1 k q1).
have one_le : 1 <= 2 * M * nu.+1%:R * exp xi * (3 * nu%:R * M * mu) ^+ k.
  apply: mulr_ege1 (exprn_ege1 _ q1); apply: mulr_ege1 exp1.
  apply: mulr_ege1; last by rewrite ler1n.
  by apply: mulr_ege1 (ltW M1); rewrite ler1n.
have C9_1 : 1 <= C9 by rewrite /C9 exprSr mulrA; exact: mulr_ege1 one_le q1.
pose beta := 2 * nu.+1%:R / sigma.
have beta0 : 0 <= beta.
  by rewrite /beta; apply: divr_ge0; [rewrite mulr_ge0 ?ler0n | exact: ltW].
have C9_bound : eta * beta * C10 <= C9.
  have -> : eta * beta * C10 =
      eta / sigma * (2 * M * nu.+1%:R * exp xi * (3 * nu%:R * M * mu) ^+ k).
    by rewrite /beta /C10; ring.
  rewrite /C9 exprSr.
  have -> : 2 * M * nu.+1%:R * exp xi * ((3 * nu%:R * M * mu) ^+ k * (3 * nu%:R * M * mu)) =
      (3 * nu%:R * M * mu) * (2 * M * nu.+1%:R * exp xi * (3 * nu%:R * M * mu) ^+ k).
    by ring.
  apply: ler_wpM2r; first exact: le_trans ler01 one_le.
  by rewrite ler_pdivrMr.
have compare y : y \in Y -> y \notin Y0 ->
    (weight V (Ball y eta) <= C10%:E * weight V (Ball y sigma))%E.
  move=> yY n0.
  have h : ~~ ((M * theta y * alpha * eta ^+ k)%:E < weight V (Ball y eta))%E.
    by move: n0; rewrite memY0 yY.
  rewrite -leNgt (finite y eta yY eta0 (ltW eta_R)) lee_fin in h.
  rewrite (finite y eta yY eta0 (ltW eta_R)) (finite y sigma yY sigma0 (ltW sigma_R)).
  rewrite -EFinM lee_fin; apply: le_trans h _.
  have hs := (htheta y yY).2 sigma sigma0 (ltW sigma_R).
  have -> : M * theta y * alpha * eta ^+ k = (M * eta ^+ k) * (alpha * theta y) by ring.
  apply: le_trans (ler_wpM2l _ hs) _.
    by apply: mulr_ge0; [exact: ltW | rewrite exprn_ge0 // ltW].
  have ratio : eta ^+ k * (sigma ^+ k)^-1 <= (3 * nu%:R * M * mu) ^+ k.
    rewrite -exprVn -exprMn; apply: lerXn2r.
    - by rewrite nnegrE; apply: mulr_ge0; [exact: ltW | rewrite invr_ge0 ltW].
    - by rewrite nnegrE (le_trans ler01 q1).
    - by rewrite ler_pdivrMr.
  have w0 : 0 <= fine (weight V (Ball y sigma)).
    by rewrite fine_ge0 //; exact: measure_nonnegative weight_measure _.
  have -> : M * eta ^+ k * ((sigma ^+ k)^-1 * fine (weight V (Ball y sigma)) * exp xi) =
      (M * exp xi * fine (weight V (Ball y sigma))) * (eta ^+ k * (sigma ^+ k)^-1).
    by ring.
  have -> : C10 * fine (weight V (Ball y sigma)) =
      (M * exp xi * fine (weight V (Ball y sigma))) * (3 * nu%:R * M * mu) ^+ k.
    by rewrite /C10; ring.
  apply: ler_wpM2l ratio.
  by rewrite !mulr_ge0 // ltW // (lt_le_trans ltr01 exp1).
have est1 : allard_6_1_estimates V1 Y1 T theta eta xi C9 C10.
  move=> y y1; have yY := fsubsetP sub1 y y1.
  move: (y1); rewrite memY1=> /and3P [_ fy n0].
  have eps_gt : sigma < t - f y := arith_eps_below fy t_lo.
  have over (z : L) : mdist y (inc z).1 < t - f y -> A1 (inc z).
    move=> hz.
    have [l1 l2] := allard_splitting_lipschitz T yt y (inc z).1.
    have hm : `|f y - f (inc z).1| <= mdist y (inc z).1.
      by apply: le_trans l1 (le_trans l2 _); rewrite inner_metric_distanceE.
    move: hm; rewrite ler_norml=> /andP [hm _].
    by rewrite /A1 /= ltrN2; exact: arith_below hm hz.
  have [h9 h10 h11] := @allard_6_1_piece R n k W V A1 T y (theta y) xi Rad eta sigma
    (t - f y) beta C9 C10 open_W is_V open_A1 (ltW xi0) sigma0 eps_gt sigma_eta eta_R beta0
    C10_1 C9_1 C9_bound (hyp5 y ^~ yY) (hyp6 y ^~ yY) (compare y yY n0) (bound1 y y1) over
    (htheta y yY).1.
  by split.
have est2 : allard_6_1_estimates V2 Y2 T theta eta xi C9 C10.
  move=> y y2; have yY := fsubsetP sub2 y y2.
  move: (y2); rewrite memY2=> /and3P [_ fy n0].
  have eps_gt : sigma < f y - t := arith_eps_above fy t_hi.
  have over (z : L) : mdist y (inc z).1 < f y - t -> A2 (inc z).
    move=> hz.
    have [l1 l2] := allard_splitting_lipschitz T yt y (inc z).1.
    have hm : `|f y - f (inc z).1| <= mdist y (inc z).1.
      by apply: le_trans l1 (le_trans l2 _); rewrite inner_metric_distanceE.
    move: hm; rewrite ler_norml=> /andP [_ hm].
    exact: arith_above hm hz.
  have [h9 h10 h11] := @allard_6_1_piece R n k W V A2 T y (theta y) xi Rad eta sigma
    (f y - t) beta C9 C10 open_W is_V open_A2 (ltW xi0) sigma0 eps_gt sigma_eta eta_R beta0
    C10_1 C9_1 C9_bound (hyp5 y ^~ yY) (hyp6 y ^~ yY) (compare y yY n0) (bound2 y y2) over
    (htheta y yY).1.
  by split.
have hY0 y : y \in Y0 ->
    ((M * theta y * alpha * (M * diam Y) ^+ k)%:E < weight V (Ball y (M * diam Y)))%E.
  by rewrite memY0=> /andP [].
have h12 := @allard_6_1_twelve R n k W V V1 V2 Y Y0 Y1 Y2 theta nu xi M Rad yt is_V local1
  local2 Rad0 M1 d0 hyp4 ytY cardnu sub0 sub1 sub2 h7 finite mono hY0.
exists theta, V1, V2, Y0, Y1, Y2; split.
- by move=> y yY; exact: (htheta y yY).1.
- by split.
- by split.
- by split.
- by split.
Qed.

End AllardSplittingLemma.

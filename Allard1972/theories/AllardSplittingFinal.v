(** Allard (1972), 6.1 and 6.2, pp. 456–458; blueprint lemma al:6.1 and
    theorem al:6.2. The statements are those of [allard_6_1_of_statements]
    (AllardSplittingLemma.v) and [allard_6_2_of_statements]
    (AllardDensitySum.v), whose divergences of form they inherit. The two
    hypotheses of those results are discharged here: blueprint lemma
    new:mono by [allard_new_mono] (AllardMonotonicityLemma.v) and
    Allard 4.10(2) by [allard_4_10_2] (AllardSliceVariation.v). In 6.2
    the property of γ, the Definition [allard_6_2_property], is written
    out. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom RealMetricBackground MetricClosedBalls MetricSubsetBackground EuclideanBallVolume
  MetricDensities MeasureUP PartialFunctionUP RealExponentialUP RealExponentialSealed.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardFiniteSetGeometry AllardOrthogonalComplement
  AllardSplittingLocal AllardSplittingLemma AllardDensitySum AllardMonotonicityLemma
  AllardSliceVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardSplittingResults.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation G := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation exp := (@RealExponential.exponential R).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation diam := (@allard_finite_diameter R X).
Local Notation nbhd := (@allard_finite_neighbourhood R X).
Local Notation Tp T := (orthogonal_projector_perp (set_val T : Hom E E)).

Section SplittingLemma.
Variable W : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` W)).
Local Notation ambient V := (@allard_local_to_ambient R n k W V).
Local Notation weight V := (varifold_weight (ambient V)).
Local Notation variation V := (@allard_local_total_first_variation R n k W V).
Local Notation tilt := (@allard_tilt_integral R n k W).
Local Notation local V := (@allard_local_varifold R n k W V).
Local Notation radon V := (forall C : set X, compact C -> C `<=` W -> (variation V C < +oo)%E).

(** Source for [allard_6_1]: Allard 6.1, p. 456, in the form of the
    blueprint (lemma al:6.1, remark rem:6.1): the open set W contains the
    closed R neighbourhood of Y, ||δV|| is a Radon measure on W, Y has at
    least two elements, and (9) carries ||V_j|| on the right. Principal
    result: [allard_6_1_of_statements] with new:mono and 4.10(2)
    discharged. *)
Theorem allard_6_1 (V : set L -> \bar R) (nu : nat) (mu xi M Rad : R) (T : G)
    (Y : {fset X}) :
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
exact: (allard_6_1_of_statements (@allard_new_mono R n k) (@allard_4_10_2 R n k)).
Qed.

End SplittingLemma.

(** Source for [allard_6_2]: Allard 6.2, p. 458, in the form of the
    blueprint (theorem al:6.2, remark rem:6.2): corresponding to 1 < λ,
    1 ≤ μ and a positive integer ν there is γ > 0 such that, for every open
    W, V ∈ V_k(W) with Radon first variation, T ∈ G(n, k), finite Y with
    at most ν elements and 0 < R with {x : dist(x, Y) ≤ R} ⊆ W,
    diam Y ≤ γR, |y − z| ≤ μ|T^⊥(y − z)| for y, z ∈ Y, and the first
    variation and tilt bounds with γ, the densities Θ^k(||V||, y) = θ(y)
    are real and α(k) Σ_{y ∈ Y} θ(y) ≤ λ R^{-k} ||V||{x : dist(x, Y) ≤ R}.
    Principal result: [allard_6_2_of_statements] with new:mono and 4.10(2)
    discharged. *)
Theorem allard_6_2 (lambda mu : R) (nu : nat) :
  (1 <= k)%N -> 1 < lambda -> 1 <= mu -> (0 < nu)%N ->
  exists2 gamma : R, 0 < gamma &
  forall (W : set X) (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R) (T : G)
      (Y : {fset X}) (Rad : R),
    let weight := varifold_weight (@allard_local_to_ambient R n k W V) in
    let variation := @allard_local_total_first_variation R n k W V in
    open W -> @allard_local_varifold R n k W V ->
    (forall C : set X, compact C -> C `<=` W -> (variation C < +oo)%E) ->
    0 < Rad -> nbhd Y Rad `<=` W -> (#|` Y| <= nu)%N -> diam Y <= gamma * Rad ->
    (forall y z : X, y \in Y -> z \in Y -> N ((y : E) - z) <= mu * N (Tp T ((y : E) - z))) ->
    (forall y r, y \in Y -> 0 < r -> r < Rad ->
      (Rad%:E * variation (Ball y r) <= gamma%:E * weight (Ball y r))%E) ->
    (forall y r, y \in Y -> 0 < r -> r < Rad ->
      (@allard_tilt_integral R n k W V T (Ball y r) <= gamma%:E * weight (Ball y r))%E) ->
    exists theta : X -> R,
      (forall y, y \in Y -> partial_function_graph (metric_density k weight) y (theta y)%:E) /\
      ((alpha * \sum_(y <- Y) theta y)%:E <= (lambda / Rad ^+ k)%:E * weight (nbhd Y Rad))%E.
Proof.
move=> k1 lambda1 mu1 nu0.
have [gamma gamma0 property] :=
  allard_6_2_of_statements (@allard_new_mono R n k) (@allard_4_10_2 R n k) k1 lambda1 mu1 nu0.
by exists gamma.
Qed.

End AllardSplittingResults.

(** Menne (2010), proof of 3.1, p. 379.
    For a fixed transverse atom, the weight of the slice in a
    coordinate box is its multiplicity times horizontal volume. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm RealNormUP NormMetric HilbertFormCompactness
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanDistributionMeasureContext
  MeasureUP MeasureBasic MeasureRestriction MeasureRestrictionSupport MeasurePushforward
  MeasureScaleIntegral MeasureScaleBorelRegular RadonMeasureUP RadonBorelRegularity RadonCompactRestriction
  CompactFiniteMeasurePushforward StructureEuclideanFiniteRadon.
From Menne2010 Require Import FlatLayerSliceExtension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerSliceMass.
Variables (R : realType) (k l : nat).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation Y := (inner_metric_space (P k)).
Local Notation F n := (real_norm_metric_space (inner_norm_real_norm (P n))).
Local Notation L := (@euclidean_lebesgue_measure R k).
Variables (mu : set X -> \bar R) (nu : set (F l) -> \bar R).
Variables (p : X -> F k) (q : X -> F l) (A : set (F k)) (B : set (F l)).
Variables (K : set X) (CA : set Y).
Hypotheses (measure_mu : is_measure mu) (radon_mu : is_radon_measure mu).
Hypothesis rectangles : forall C D, compact C -> compact D -> C `<=` A -> D `<=` B ->
  mu ((p @^-1` C) `&` (q @^-1` D)) = (L C*nu D)%E.

Theorem menne_flat_layer_slice_mass (y : F l) (j : nat) :
  open A -> B y -> (0 < j)%N -> nu [set y] = (j%:R)%:E ->
  continuous p -> continuous q -> compact K -> compact CA -> A `<=` CA ->
  (p @^-1` A) `&` (q @^-1` B) `<=` K ->
  forall C, C `<=` A ->
    mu ((p @^-1` C) `&` (q @^-1` [set y])) = (L C*(j%:R)%:E)%E.
Proof.
move=> open_A By j0 atom cp cq compact_K compact_CA A_CA covers.
pose J := K `&` (q @^-1` [set y]).
have closed_slice : closed (q @^-1` [set y]).
  apply: (continuous_closedP q).1 cq _ _.
  exact: (compact_closed (@metric_hausdorff R (F l)) (@compact_set1 (F l) y)).
have compact_J : compact J.
  apply: (@subclosed_compact X J K); [|exact: compact_K | by move=> x [hx _]].
  exact: closedI (compact_closed (@metric_hausdorff R X) compact_K) closed_slice.
pose p_inner (x : X) := (p x : Y).
have cp_inner : continuous p_inner.
  move=> x.
  exact: continuous_comp (@cp x) (@euclidean_distribution_norm_to_inner R k (p x)).
pose rho := measure_pushforward p_inner (measure_restrict mu J).
have [measure_rho [regular_rho finite_rho]] :=
  @compact_finite_continuous_pushforward R X Y mu measure_mu (radon_borel_regular measure_mu radon_mu)
    J p_inner (@metric_hausdorff R Y) compact_J (@radon_compact_finite R X mu radon_mu J compact_J) cp_inner.
have radon_rho := @structure_euclidean_finite_borel_radon R k rho measure_rho regular_rho finite_rho.
pose LL := measure_restrict L CA.
have measure_LL := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R k) CA.
have radon_LL := radon_measure_compact_restriction (@euclidean_lebesgue_is_measure R k)
  (@euclidean_lebesgue_radon R k) compact_CA.
have positive_j : (0 < (j%:R : R))%R by rewrite ltr0n.
pose tau := @measure_scale R Y j%:R LL.
have measure_tau := @measure_scale_is_measure R Y LL j%:R measure_LL positive_j.
have regular_tau := @measure_scale_borel_regular R Y LL measure_LL j%:R
  positive_j (radon_borel_regular measure_LL radon_LL).
have finite_tau : (tau setT < +oo)%E.
  apply: (measure_scale_finite measure_LL positive_j _).2.
  rewrite /LL /measure_restrict setIT.
  exact: (@radon_compact_finite R Y L (@euclidean_lebesgue_radon R k) CA compact_CA).
have radon_tau := @structure_euclidean_finite_borel_radon R k tau measure_tau regular_tau finite_tau.
have open_AY : @open Y A.
  exact: (continuousP (fun x : Y => (x : F k))).1
    (@euclidean_distribution_inner_to_norm R k) A open_A.
have sliceE C : C `<=` A -> rho C = mu ((p @^-1` C) `&` (q @^-1` [set y])).
  move=> C_A; rewrite /rho /measure_pushforward /measure_restrict /J.
  congr (mu _); apply/seteqP; split=> x.
  - by move=> [[_ qx] px].
  - move=> [px qx]; split; last exact: px.
    split; last exact: qx.
    exact: covers x (conj (C_A _ px) (eq_ind_r B By qx)).
have compact_agreement C : @compact Y C -> C `<=` A -> rho C = tau C.
  move=> compact_C C_A.
  have compact_CF : @compact (F k) C.
    have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R k)) compact_C.
    by rewrite image_id in h.
  have y_B : [set y] `<=` B by move=> z ->.
  rewrite (sliceE C C_A) (@rectangles C [set y] compact_CF (@compact_set1 (F l) y) C_A y_B) atom.
  rewrite /tau /measure_scale /LL (measure_restrict_subset_value _ (subset_trans C_A A_CA)).
  by rewrite muleC.
move=> C C_A.
have same := @menne_flat_layer_slice_extend R Y rho tau A measure_rho radon_rho measure_tau radon_tau
  open_AY compact_agreement C C_A.
rewrite (sliceE C C_A) /tau /measure_scale /LL (measure_restrict_subset_value _ (subset_trans C_A A_CA)) in same.
by rewrite muleC.
Qed.

End FlatLayerSliceMass.

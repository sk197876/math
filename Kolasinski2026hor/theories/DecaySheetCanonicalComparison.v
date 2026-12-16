(** Kolasiński, Lemma 9.15. Apply the restricted comparison to
    the canonical sheets over a measurable subset of the base
    ball, using the height of the centred multiple point map. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanRectangularAdjoint EuclideanLebesgueDimensions MeasureUP MeasureSplit MeasureRestriction
  HausdorffMeasure MetricClosedBalls CoveringFamilyUP LipschitzUP CountingMeasure NonnegativeSum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry DecaySheetCarrier DecaySheetUnion
  DecaySheetRectifiability DecaySheetRestrictedComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetCanonicalComparison.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable V : set GB -> \bar R.
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation projection := (fun z : X n => (p z : X k)).
Variables (X0 : set (X k)) (f : X k -> menne_multiple_point_space (X l) Q).
Local Notation N := (@mk2_9_15_sheet_carrier R k l Q p q X0 f).
Variables (B D : J -> set (X k)) (u : J -> X k -> X l) (Lip : R).
Local Notation chart a := (fun x : X k => ((j x+i (u a x))%R:X n)).
Local Notation F a := (chart a @` D a).
Local Notation W := (fun U : set GB => nonnegative_sum setT (fun a => @set_varifold R n k (F a) U)).

Theorem mk2_9_15_canonical_comparison_over_base (rho : R) (G : set (X k)) :
  mk2_8_2_projections T p q -> is_rectifiable_varifold V -> 0 <= Lip <= 1 -> 0 < rho ->
  X0 0 -> f 0 = menne_repeated_point Q (0:X l) ->
  (forall x y, X0 x -> X0 y -> menne_matching_distance (f x) (f y) <= Lip*mdist x y) ->
  (forall a, D a `<=` B a /\ Leb (B a `\` D a) = 0%E /\ metric_set_bounded (D a) /\ measure_measurable Leb (D a)) ->
  (forall a, is_metric_lipschitz_bound setT (u a) Lip) ->
  (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x = y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall U, (W U <= V U)%E) ->
  measure_measurable Leb G -> G `<=` metric_closed_ball (0:X k) rho ->
  let C := @mk2_closed_cylinder R n k T (0:X n) rho rho in
  let P := projection @^-1` G in
  @is_locally_rectifiable_set R n k (N `&` P) /\
  forall U, (@set_varifold R n k (N `&` P) U <= measure_restrict W (pi @^-1` P) U <=
    measure_restrict V (pi @^-1` C) U)%E.
Proof.
move=> frame rect_V small rho0 centre f0 lip domains lips charts counts ordered measured near C P.
have raw := @mk2_9_15_sheet_carrier_is_union R k l Q J p q X0 f B u charts counts.
have included a : F a `<=` N.
  rewrite raw; move=> z [x Dx <-]; exists a=> //; exists x=> //.
  exact: (domains a).1 x Dx.
have rect_over A (measured_A : measure_measurable Leb A) a :
    @is_locally_rectifiable_set R n k (F a `&` projection @^-1` A).
  have [_ [_ [bounded_D measured_D]]] := domains a.
  exact: (@mk2_9_15_sheet_rectifiable_over R k l T p q (u a) (D a) A Lip frame (lips a) bounded_D measured_D measured_A).
have rect_F a : @is_locally_rectifiable_set R n k (F a).
  have h := rect_over setT (measure_measurable_whole (euclidean_lebesgue_is_measure R k)) a.
  by move: h; rewrite preimage_setT setIT.
have omitted := @mk2_9_15_sheet_carrier_null_deficit R k l Q J T p q X0 f B D u (fun _ => Lip)
  frame lips raw (fun a => (domains a).2.1).
have small_cylinder := @mk2_9_15_sheet_carrier_in_cylinder R k l Q T p q X0 f Lip rho G
  frame small (ltW rho0) centre f0 lip near.
exact: (@mk2_9_15_restricted_carrier_comparison R n k J V (fun a => F a) N P C
  (ltac:(by rewrite leq_addr)) rect_V rect_F (rect_over G measured) included omitted small_cylinder ordered).
Qed.

End DecaySheetCanonicalComparison.

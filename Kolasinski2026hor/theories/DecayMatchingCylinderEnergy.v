(** Kolasiński, Lemma 9.22, equation (ip:tilt). Use 9.15 to
    compare the chosen sheet carrier to the actual cylinder cut.
    The squared tilt of that cut is the one defining the excess. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology normedtype num_normedtype.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions FiniteCoordinates
  InnerMetric InnerNorm EuclideanRectangularAdjoint EuclideanHomOperator CoveringFamilyUP MetricSubsetBackground
  LipschitzUP NormDifferentialUP MeasureUP MeasureRestriction MeasureAlmostUP MeasureSubsetIntegral CountingMeasure NonnegativeSum
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry DecayExcess DecayComparisonTiltIntegral
  DecayGradientCarrierComparison DecayMatchingCanonicalTiltEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingCylinderEnergy.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation adjp := (euclidean_rectangular_adjoint p).
Local Notation adjq := (euclidean_rectangular_adjoint q).
Local Notation proj S := (set_val (S : GA) : Hom (E n) (E n)).
Variables (s Lip : R) (V : set GB -> \bar R) (X0 W : set (X m)).
Variables (B D : J -> set (X m)) (u : J -> X m -> X l).
Variables (f : X m -> menne_multiple_point_space (X l) Q) (v : X m -> X l).
Variables (Dv : X m -> Hom (E m) (E l)) (M : X m -> GA).
Variables (K : X m -> R^o) (DK : X m -> Hom (E m) R^o).
Local Notation U := (@metric_open_ball R (X m) 0 s).
Local Notation A := (U `&` X0).
Local Notation cylinder := (@mk2_closed_cylinder R n m T (0:X n) s s).
Local Notation cut := (measure_restrict V (pi @^-1` cylinder)).
Local Notation w a := (fun x : X m => (adjp x+adjq (u a x):X n)).
Local Notation sheets := (fun S : set GB => nonnegative_sum setT (fun a => @set_varifold R n m (w a @` D a) S)).
Local Notation slope := (@euclidean_operator_norm R m l).
Local Notation tilt := (fun z : GB => @euclidean_operator_norm R n n (proj z.2-proj (M (p z.1)))).
Local Notation square := (fun z : GB => (tilt z)^+2).
Local Notation h x := (menne_matching_distance (f x) (menne_repeated_point Q (v x))).
Local Notation length x := (N m ([ffun e : 'I_m => DK x (@coordinate_basis R m e)] : X m)).
Local Notation psi := (fine (@mk2_9_8_normalised_excess R s m
  (measure_subset_upper_integral V (pi @^-1` cylinder) (real_total_integrand square)))).

Theorem mk2_9_22_matching_gradient_cylinder_energy :
  mk2_8_2_projections T p q -> (0 < Q)%N -> is_rectifiable_varifold V -> 0 < s -> 0 <= Lip <= 1/2 ->
  X0 0 -> f 0=menne_repeated_point Q (0:X l) ->
  (forall x y, X0 x -> X0 y -> menne_matching_distance (f x) (f y) <= Lip*mdist x y) ->
  U `<=` W -> measure_measurable Leb U -> measure_measurable Leb X0 -> (Leb U < +oo)%E ->
  (forall a, measure_measurable Leb (B a) /\ D a `<=` B a /\ Leb (B a `\` D a)=0%E /\
    metric_set_bounded (D a) /\ measure_measurable Leb (D a)) ->
  (forall a, is_metric_lipschitz_bound setT (u a) Lip) ->
  (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x=y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall S, (sheets S <= V S)%E) ->
  (forall x, W x -> has_norm_differential (N m) (N l) W v x (Dv x)) ->
  (forall x, U x -> slope (Dv x) <= 1/2 /\
    (forall z, proj (M x) z=z <-> range (adjp+hom_comp adjq (Dv x)) z)) ->
  (forall x, A x -> h x=K x) ->
  measure_almost_everywhere Leb [set x : X m | has_norm_differential (N m) (fun y : R^o => `|y|) setT K x (DK x)] ->
  is_measure_measurable_function Leb (partial_function_total (fun x : X m => (length x : real_line_metric R))) ->
  (forall x, length x <= 2) -> continuous (tilt : GB -> R^o) -> (forall z, 0 <= tilt z <= 1) ->
  0 <= psi /\ exists a, 0 <= a /\
    is_measure_subset_integral Leb A (real_total_integrand (fun x => (length x)^+2)) a%:E /\ a <= 2*Q%:R*s^+m*psi^+2.
Proof.
move=> frame Q0 rect_V s0 /andP[Lip0 Lip_half] at_zero f0 lip UW meas_U meas_X finite_U domains lips support counts
  ordered smooth comparison agrees ordinary measured_length length_cap cont tilt_range.
have half1 : (1/2:R) <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
have small : 0 <= Lip <= 1 by apply/andP; split=> //; exact: le_trans Lip_half half1.
have lips_half a : is_metric_lipschitz_bound setT (u a) (1/2).
  split; first by rewrite divr_ge0 ?ler0n.
  by move=> x y _ _; exact: le_trans ((lips a).2 x y Logic.I Logic.I) (ler_wpM2r (mdist_ge0 x y) Lip_half).
have [p_lips [rect [domination _]]] := @mk2_9_17_gradient_carrier_comparison R m l Q J T p q V X0 f B D u Lip s s
  frame rect_V small s0 (lexx s) at_zero f0 lip (fun a => (domains a).2) lips support counts ordered meas_U meas_X.
have cont2 : continuous (square : GB -> R^o).
  move=> z; have same : (square : GB -> R^o)=(fun z : GB => tilt z*tilt z) by apply: funext=> y; rewrite expr2.
  by rewrite same; exact: cvgM (cont z) (cont z).
have [is_cut [finite_cut [psi0 I]]] := @mk2_9_17_comparison_tilt_cylinder_integral R m n T V s square
  s0 rect_V.1 cont2 (fun _ => sqr_ge0 _).
have tilt_cap z : square z <= 1.
  by have h := @lerXn2r R 2 _ _ (andP (tilt_range z)).1 ler01 (andP (tilt_range z)).2; rewrite expr1n in h.
split; first exact psi0.
have [a [a0 [integral bound]]] := @mk2_9_22_canonical_matching_tilt_integral R k l Q J T p q U X0 W B u f v Dv M K DK cut
  1 (s^+m*psi^+2) frame Q0 UW meas_U meas_X finite_U (fun a => (domains a).1) support counts lips_half smooth
  comparison agrees ordinary measured_length length_cap p_lips rect is_cut finite_cut domination cont ler01 tilt_cap I.
exists a; split=> //; split=> //.
by rewrite mulrA in bound.
Qed.

End DecayMatchingCylinderEnergy.

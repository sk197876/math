(** Kolasiński, Lemmas 9.17 and 9.19.
    Use the gradient estimates of the two comparison scales
    in the canonical-sheet equation defect. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology cardinality ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts Hom
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanHomOperator EuclideanHomCompositionBound
  EuclideanLebesgueDimensions EuclideanJacobianMeasurable EuclideanRectangularAdjoint HausdorffMeasure
  Distributions LipschitzUP LipschitzBasic CoveringFamilyUP MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureSubsetIntegral MeasureRestriction MeasureSupport MeasureAlmostUP MeasurableFunctionUP MeasurableGraphEquivalence
  RestrictedFunctionMeasurability PartialFunctionUP PartialFunctionBasic CountingMeasure NonnegativeSum SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds
  AllardFirstVariationFunctional.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement.
From Menne2012 Require Import Approximation315Function MultiplePointAverage.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry AreaIntegrand EllipticOperators Ellipticity
  NegativeNorms DecayCanonicalSheetFluxGeometry DecayActualLipschitzGradient DecayGoodFibreRestriction
  DecayDefectCanonicalSheets DecayGradientErrorsAtScales DecayExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayDefectFromComparisonScales.
Variables (R : realType) (k l Q : nat).
Local Notation J := [the countType of ((nat * nat * nat)%type : Type)].
Local Notation m := k.+1.
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation H := (Hom (E m) (E l)).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation W0 := (inner_metric_space HP).
Local Notation NH := (inner_norm HP).
Local Notation NHnorm := (inner_norm_real_norm HP).
Local Notation B0 := (S_m H R^o 2).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation op := (@symmetric_operator_norm R H R^o NH NHnorm.1 abs 2).
Local Notation Lap := (@mk2_6_5_laplacian_form R m l).
Local Notation area := (@mk2_7_2_area_integrand R m l).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation HK := (@hausdorff_measure R (X n) m).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (V : set GB -> \bar R) (A : set (X n)).
Local Notation weight := (varifold_weight V).
Local Notation X0 := (mk2_8_2_X weight p A Q).
Local Notation f := (@menne_3_15_f R m l weight p q A Q).
Local Notation G := (A `&` (fun z : X n => (p z : X m)) @^-1` X0).
Variables (s r0 epsilon delta eta Lambda xi C1 L eps : R).
Local Notation rho j := ((2:R)^+j*s).
Local Notation C2 := ((2:R)^+(9 * m+3)%N * m%:R*Q%:R+8 * m%:R*C1).
Local Notation U := (@metric_open_ball R (X m) (0:X m) (64*s)).
Local Notation cut := (@mk2_closed_cylinder R n m T (0:X n) (64*s) (delta*(64*s)) `&`
  [set z : X n | N m (p z) < 64*s]).
Local Notation omitted := (measure_restrict weight (~` G) cut).
Local Notation mu := (measure_restrict Leb U).
Local Notation scale := (s^+m*xi^+2).
Variables (hU : forall x, U x -> norm_domain_interior (N m) U x).
Local Notation DD := (@distribution_space R (E m) (E l) (N m) (N l) (GN m) (GN l) U hU).
Local Notation L_act := (@mk2_6_2_L_action R m l U hU U).
Local Notation neg_norm := (@mk2_6_6_negative_norm R m l U hU 0 +oo).
Variables (dPhi dG : H -> Hom H R^o) (Hess : H -> B0) (g : X m -> X l).
Variables (v : R -> X m -> X l) (D_v : R -> X m -> W0) (P : R -> X m -> GA).
Local Notation Dv := (D_v (rho 10)).
Local Notation Dg := (@mk2_9_19_total_lipschitz_gradient R m l g).
Variables (B D : J -> set (X m)) (u : J -> X m -> X l) (S : J -> X m -> GA).
Local Notation Du a := (@mk2_9_19_total_lipschitz_gradient R m l (u a)).
Local Notation chart a := (fun x : X m => (j x+i (u a x):X n)).
Local Notation F a := (chart a @` D a).
Local Notation W := (fun K : set GB => nonnegative_sum setT (fun a => @set_varifold R n m (F a) K)).
Local Notation field K D := (is_measure_measurable_function (measure_restrict Leb K) (partial_function_total (fun x => (D x : W0)))).
Variable Sg : DD.
Local Notation W0r r := (@metric_open_ball R (X m) (0:X m) (4*r)).
Local Notation projection P := (set_val (P : GA) : Hom (E n) (E n)).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation C r := (@mk2_closed_cylinder R n m T (0:X n) r r).
Local Notation tilt r := (fun z : GB => @euclidean_operator_norm R n n (projection z.2-projection (P r (p z.1)))).
Local Notation psi r := (fine (@mk2_9_8_normalised_excess R (r/2) m
  (measure_subset_upper_integral V (pi @^-1` C (r/2)) (real_total_integrand (fun z : GB => (tilt r z)^+2))))).

Theorem mk2_9_19_defect_from_comparison_scales :
  (0 < Q)%N -> mk2_8_2_projections T p q -> 0 < (2:R)^+18*s < r0 ->
  0 <= epsilon <= 1/8 -> epsilon <= 2*delta -> delta <= 1 ->
  is_rectifiable_varifold V -> (V setT < +oo)%E -> is_stationary_in V (@metric_open_ball R (X n) (0:X n) r0) ->
  A `<=` menne_cylinder T (0:X n) r0 r0%:E -> mk2_8_2_f_requirement weight p q A f ->
  (forall z, measure_support weight z -> N n z < 4*r0 -> N l (q z) <= epsilon*N n z/4) ->
  measure_measurable Leb U -> (Leb U < +oo)%E -> measure_measurable Leb X0 ->
  (Leb (U `\` X0)+omitted <= (C1*scale)%:E)%E -> 0 <= C1 -> 0 <= L ->
  (forall a, measure_measurable Leb (B a) /\ D a `<=` B a /\ Leb (B a `\` D a)=0%E /\ measure_measurable Leb (D a)) ->
  (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x=y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall a, is_metric_lipschitz_bound setT (u a) Lambda) -> 0 <= Lambda <= 1/2 -> Lambda <= eta/(Num.sqrt m%:R) ->
  (forall a x, D a x -> has_norm_differential (N m) (N l) setT (u a) x (@current_map_differential R m l setT (u a) x)) ->
  (forall a, F a `<=` G /\ is_metric_lipschitz setT (chart a) /\ @is_locally_rectifiable_set R n m (F a) /\
    (forall x, D a x -> partial_function_graph (extended_euclidean_jacobian (chart a)) x
      (area (@current_map_differential R m l setT (u a) x))%:E) /\
    (forall x, D a x -> partial_function_graph (@approximate_tangent_plane R n m (measure_restrict HK (F a)))
      (chart a x) (S a x) /\ forall z, (set_val (S a x) : Hom (E n) (E n)) z=z <->
        exists y, (j+hom_comp i (@current_map_differential R m l setT (u a) x)) y=z)) ->
  (forall K, (W K <= V K)%E) -> measure_measurable weight G -> varifold_weight W G=weight G ->
  (forall x, X0 x -> g x=menne_multiple_point_average (f x)) -> is_metric_lipschitz_bound setT g 1 ->
  L_act dG Dg Sg -> L_act dG Dv 0 ->
  0 <= eps < 1 -> dG 0=0 -> (forall z, (op (Hess z-Lap)%R <= eps%:E)%E) ->
  (forall z z', (op (Hess z-Hess z')%R <= (L*NH (z-z'))%:E)%E) ->
  (forall z, exists D' : H -> Hom H R^o,
    (forall w, has_norm_differential NH abs setT (fun w' => dG w' z) w (D' w)) /\
    forall w u', D' w u'=elliptic_form_value (Hess w) u' z) ->
  (forall w, has_norm_differential NH abs setT area w (dPhi w)) -> (forall w, NH w <= eta -> dPhi w=dG w) ->
  X0 0 -> f 0=menne_repeated_point Q (0:X l) ->
  (forall x y, X0 x -> X0 y -> menne_matching_distance (f x) (f y) <= Lambda*mdist x y) ->
  (forall a, metric_set_bounded (D a)) ->
  (forall r, r=rho 7 \/ r=rho 10 ->
    [ /\ (forall x, W0r r x -> has_norm_differential (N m) (N l) (W0r r) (v r) x (D_v r x)),
      (forall x, U x -> euclidean_operator_norm (D_v r x) <= 1/2),
      (forall x z, U x -> projection (P r x) z=z <-> range (j+hom_comp i (D_v r x)) z),
      field U (D_v r) & continuous (tilt r : GB -> R^o) /\
        (forall z, 0 <= tilt r z <= 1) /\ psi r <= xi ]) ->
  ((s^-m)%:E * neg_norm Sg <= ((C2*L+7 * m%:R*C1)*xi^+2)%:E)%E.
Proof.
move=> Q0 frame radius tolerance margin delta1 rect_V finite_V stationary admissible fits cone
  measured_U finite_U measured_X0 bad C10 L0 domains support_B counts lips small Lambda_eta actual chart_data
  ordered measured_G equal_weights average lip_g action_g homogeneous eps_range zero close lip derivative
  exact_area agreement centre f0 lip_f bounded_domains comparison.
have s0 : 0 < s.
  have power0 : 0 < (2:R)^+18 by rewrite exprn_gt0 ?ltr0n.
  by move: (andP radius).1; rewrite -{1}(mulr0 ((2:R)^+18)) ltr_pM2l.
have r6 : rho 6 = 64*s by rewrite !exprS expr0; ring.
have U_eq : @metric_open_ball R (X m) (0:X m) (rho 6)=U by rewrite r6.
have C20 : 0 <= C2.
  by apply: addr_ge0; rewrite !mulr_ge0 ?ler0n ?exprn_ge0.
have half1 : (1/2:R) <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
have Lambda1 := le_trans (andP small).2 half1.
have bad_holes : (Leb (U `\` X0) <= (C1*scale)%:E)%E.
  apply: le_trans _ bad.
  have plus := leeD (lexx (Leb (U `\` X0)))
    (measure_nonnegative (measure_restrict_is_measure (allard_3_1 rect_V.1).1 (~` G)) cut).
  by rewrite adde0 in plus.
have sheet_domains a : measure_measurable Leb (B a) /\ D a `<=` B a /\ Leb (B a `\` D a)=0%E /\
    metric_set_bounded (D a) /\ measure_measurable Leb (D a).
  have [meas_B [sub [null meas_D]]] := domains a.
  exact: (conj meas_B (conj sub (conj null (conj (bounded_domains a) meas_D)))).
have agree_a a x (h : D a x) : Du a x=@current_map_differential R m l setT (u a) x.
  have [_ [agrees _]] := @mk2_9_19_lipschitz_gradient_data R m l (u a) Lambda (lips a).
  exact: agrees x _ (actual a x h).
have jacobian a x : D a x -> partial_function_graph (extended_euclidean_jacobian (chart a)) x (area (Du a x))%:E.
  move=> Dx; rewrite agree_a //.
  exact: (chart_data a).2.2.2.1 x Dx.
have tangent a x : D a x -> partial_function_graph (@approximate_tangent_plane R n m (measure_restrict HK (F a)))
    (chart a x) (S a x).
  move=> Dx; exact: ((chart_data a).2.2.2.2 x Dx).1.
have fixed a x z : D a x -> projection (S a x) z=z <-> range (j+hom_comp i (Du a x)) z.
  move=> Dx; rewrite agree_a //.
  have chart_fixed := ((chart_data a).2.2.2.2 x Dx).2 z.
  split.
  - by move/chart_fixed=> [y hy]; exists y.
  by move=> [y _ hy]; apply/chart_fixed; exists y.
have [a7 [a10 [e [total [_ energy10 sheets sum_e [a70 combined]]]]]] :=
  @mk2_9_17_gradient_errors_at_comparison_scales R k l Q T p q V X0 f g B D u S v D_v P s Lambda C1 xi
    frame Q0 rect_V s0 small centre f0 lip_f lip_g average
    (ltac:(by rewrite U_eq)) measured_X0 (ltac:(by rewrite U_eq)) (ltac:(by rewrite U_eq))
    sheet_domains support_B counts lips jacobian tangent fixed ordered
    (ltac:(by move=> r hr; rewrite U_eq; exact: comparison)).
rewrite U_eq in energy10 sheets.
have small_energy : a10+total <= C2*scale.
  apply: le_trans _ combined.
  by have h := lerD a70 (lexx (a10+total)); rewrite add0r addrA in h.
have [_ slope_v _ measured_v _] := comparison (rho 10) (or_intror erefl).
exact (@mk2_9_19_defect_on_canonical_sheets R k l Q J T p q V A s r0 epsilon delta eta Lambda xi C1 C2 L eps
  hU dPhi dG Hess g Dv B D u S Sg a10 total e Q0 frame radius tolerance margin delta1 rect_V.1 finite_V stationary
  admissible fits cone measured_U finite_U measured_X0 bad C10 C20 L0 domains support_B counts lips Lambda1 Lambda_eta
  actual chart_data ordered measured_G equal_weights average lip_g (fun x Ux => le_trans (slope_v x Ux) half1)
  measured_v action_g homogeneous eps_range zero close lip derivative exact_area agreement energy10
  (fun a => (sheets a).2) (fun a => (sheets a).1) sum_e small_energy).
Qed.

End DecayDefectFromComparisonScales.

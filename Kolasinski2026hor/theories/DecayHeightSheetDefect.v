(** Kolasiński, Lemmas 9.17, 9.19 and 9.24. Choose the canonical
    sheets on the compact cut once for both the energy and defect. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology cardinality ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts Hom
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanHomOperator EuclideanHomCompositionBound
  EuclideanLebesgueDimensions EuclideanJacobianMeasurable EuclideanRectangularAdjoint HausdorffMeasure
  Distributions LipschitzUP LipschitzBasic CoveringFamilyUP MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureSubsetIntegral MeasureRestriction MeasureSupport MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasurableGraphEquivalence
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeLowerIntegral
  PartialZeroExtension ZeroExtensionNonnegative PartialExtendedOrderLoci
  ExtendedRealOrderTopology
  RestrictedFunctionMeasurability PartialFunctionUP PartialFunctionBasic CountingMeasure NonnegativeSum SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds
  AllardFirstVariationFunctional.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement.
From Menne2012 Require Import Approximation315Function MultiplePointAverage.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry AreaIntegrand EllipticOperators Ellipticity
  NegativeNorms DecayCanonicalSheetFluxGeometry DecayActualLipschitzGradient DecayGoodFibreRestriction
  DecayDefectCanonicalSheets DecayGradientErrorsAtScales DecayExcess.

From MK2 Require Import DecayDefectFromComparisonScales DecaySheetAtScaleGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHeightSheetDefect.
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
Local Notation field K D := (is_measure_measurable_function (measure_restrict Leb K) (partial_function_total (fun x => (D x : W0)))).
Local Notation W0r r := (@metric_open_ball R (X m) (0:X m) (4*r)).
Local Notation projection P := (set_val (P : GA) : Hom (E n) (E n)).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation C r := (@mk2_closed_cylinder R n m T (0:X n) r r).
Local Notation tilt r := (fun z : GB => @euclidean_operator_norm R n n (projection z.2-projection (P r (p z.1)))).
Local Notation psi r := (fine (@mk2_9_8_normalised_excess R (r/2) m
  (measure_subset_upper_integral V (pi @^-1` C (r/2)) (real_total_integrand (fun z : GB => (tilt r z)^+2))))).

Theorem mk2_9_24_canonical_energy_and_defect :
  (0 < Q)%N -> 0 < r0 -> mk2_8_2_projections T p q -> 0 < (2:R)^+18*s < r0 ->
  0 <= epsilon <= 1/8 -> epsilon <= 2*delta -> delta <= 1 ->
  is_rectifiable_varifold V -> (V setT < +oo)%E -> is_stationary_in V (@metric_open_ball R (X n) (0:X n) r0) ->
  A `<=` menne_cylinder T (0:X n) r0 r0%:E -> mk2_8_2_f_requirement weight p q A f ->
  (forall z, measure_support weight z -> N n z < 4*r0 -> N l (q z) <= epsilon*N n z/4) ->
  measure_measurable Leb U -> (Leb U < +oo)%E -> measure_measurable Leb X0 ->
  (Leb (U `\` X0)+omitted <= (C1*scale)%:E)%E -> 0 <= C1 -> 0 <= L ->
  0 <= Lambda <= 1/2 -> Lambda <= eta/(Num.sqrt m%:R) ->
  (forall x, X0 x -> g x=menne_multiple_point_average (f x)) -> is_metric_lipschitz_bound setT g 1 ->
  L_act dG Dv 0 ->
  0 <= eps < 1 -> dG 0=0 -> (forall z, (op (Hess z-Lap)%R <= eps%:E)%E) ->
  (forall z z', (op (Hess z-Hess z')%R <= (L*NH (z-z'))%:E)%E) ->
  (forall z, exists D' : H -> Hom H R^o,
    (forall w, has_norm_differential NH abs setT (fun w' => dG w' z) w (D' w)) /\
    forall w u', D' w u'=elliptic_form_value (Hess w) u' z) ->
  (forall w, has_norm_differential NH abs setT area w (dPhi w)) -> (forall w, NH w <= eta -> dPhi w=dG w) ->
  X0 0 -> f 0=menne_repeated_point Q (0:X l) ->
  (forall x y, X0 x -> X0 y -> menne_matching_distance (f x) (f y) <= Lambda*mdist x y) ->
  (forall r, r=rho 7 \/ r=rho 10 ->
    [ /\ (forall x, W0r r x -> has_norm_differential (N m) (N l) (W0r r) (v r) x (D_v r x)),
      (forall x, U x -> euclidean_operator_norm (D_v r x) <= 1/2),
      (forall x z, U x -> projection (P r x) z=z <-> range (j+hom_comp i (D_v r x)) z),
      field U (D_v r) & continuous (tilt r : GB -> R^o) /\
        (forall z, 0 <= tilt r z <= 1) /\ psi r <= xi ]) ->
  exists energy,
    is_elliptic_gradient_square U (fun x => Dg x-D_v (rho 7) x) energy /\
    energy <= C2*s^+m*xi^+2 /\
    forall Sg : DD, L_act dG Dg Sg -> ((s^-m)%:E * neg_norm Sg <= ((C2*L+7 * m%:R*C1)*xi^+2)%:E)%E.
Proof.
move=> Q0 r00 frame radius tolerance margin delta1 rect_V finite_V stationary admissible fits cone
  measured_U finite_U measured_X0 bad C10 L0 small Lambda_eta
  average lip_g homogeneous eps_range origin close lip derivative exact_area agreement centre f0 lip_f comparison.
have [B [D [u [S [domains [lips [support_B [counts [actual [chart_data [dominated [measured_G weights]]]]]]]]]]]] :=
  @mk2_9_18_geometry_of_canonical_sheets R m l Q V T p q A r0 Lambda r0%:E
    r00 (andP small).1 Q0 frame rect_V admissible fits measured_X0 (conj (andP small).1 lip_f).
pose chart a := (fun x : X m => (j x+i (u a x):X n)).
pose F a := chart a @` D a.
pose W K := nonnegative_sum setT (fun a => @set_varifold R n m (F a) K).
pose Du a := @mk2_9_19_total_lipschitz_gradient R m l (u a).
have ordered K : (W K <= V K)%E.
  apply: le_trans (dominated K) _.
  rewrite /measure_restrict; apply: (@measure_mono R GB V (varifold_measure rect_V.1)).
  by move=> z [].
have s0 : 0 < s.
  have power0 : 0 < (2:R)^+18 by rewrite exprn_gt0 ?ltr0n.
  by move: (andP radius).1; rewrite -{1}(mulr0 ((2:R)^+18)) ltr_pM2l.
have scale6 : rho 6 = 64*s by rewrite -natrX.
have U_eq : @metric_open_ball R (X m) (0:X m) (rho 6)=U by rewrite scale6.
have bad_holes : (Leb (U `\` X0) <= (C1*scale)%:E)%E.
  apply: le_trans _ bad.
  have plus := leeD (lexx (Leb (U `\` X0)))
    (measure_nonnegative (measure_restrict_is_measure (allard_3_1 rect_V.1).1 (~` G)) cut).
  by rewrite adde0 in plus.
have sheet_domains a : measure_measurable Leb (B a) /\ D a `<=` B a /\ Leb (B a `\` D a)=0%E /\
    metric_set_bounded (D a) /\ measure_measurable Leb (D a).
  have [meas_B [sub [null [meas_D bounded_D]]]] := domains a.
  by split=> //; split=> //; split=> //; split.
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
have [a7 [a10 [e [total [energy7 energy10 sheets sum_e [a70 combined]]]]]] :=
  @mk2_9_17_gradient_errors_at_comparison_scales R k l Q T p q V X0 f g B D u S v D_v P s Lambda C1 xi
    frame Q0 rect_V s0 small centre f0 lip_f lip_g average
    (ltac:(by rewrite U_eq)) measured_X0 (ltac:(by rewrite U_eq)) (ltac:(by rewrite U_eq))
    sheet_domains support_B counts lips jacobian tangent fixed ordered
    (ltac:(by move=> r hr; rewrite U_eq; exact: comparison)).
rewrite U_eq in energy7.
have total0 : 0 <= total.
  rewrite -lee_fin -sum_e; exact: nonnegative_sum_nonnegative.
have a100 : 0 <= a10.
  pose square := real_total_integrand (fun x : X m => (NH (Dg x-D_v (rho 10) x))^+2).
  have square_nonneg : measure_almost_everywhere Leb (partial_extended_nonnegative_locus square).
    apply: (@measure_almost_everywhere_mono R (X m) Leb LM _ _ _ (measure_almost_everywhere_true LM))=> x _.
    exists ((NH (Dg x-D_v (rho 10) x))^+2)%:E; split; first exact/real_total_integrand_graph.
    by rewrite lee_fin sqr_ge0.
  have nonneg := @measure_lower_integral_nonnegative R (X m) Leb LM _
    (@zero_extension_nonnegative_almost R (X m) Leb LM (@metric_open_ball R (X m) 0 (rho 6)) square square_nonneg).
  have value := measure_lower_integral_unique energy10.2.2 (measure_lower_integral_specification Leb _).
  by rewrite -lee_fin value.
exists a7; split=> //; split.
- rewrite -mulrA; apply: le_trans _ combined.
  have positive : 0 <= a10+total := addr_ge0 a100 total0.
  by rewrite -addrA lerDl.
move=> Sg action_g.
exact: (@mk2_9_19_defect_from_comparison_scales R k l Q T p q V A s r0 epsilon delta eta Lambda xi C1 L eps
  hU dPhi dG Hess g v D_v P B D u S Sg Q0 frame radius tolerance margin delta1 rect_V finite_V stationary admissible fits cone
  measured_U finite_U measured_X0 bad C10 L0
  (fun a => let h := domains a in conj h.1 (conj h.2.1 (conj h.2.2.1 h.2.2.2.1)))
  support_B counts lips small Lambda_eta actual chart_data ordered measured_G weights average lip_g action_g homogeneous
  eps_range origin close lip derivative exact_area agreement centre f0 lip_f (fun a => (domains a).2.2.2.2) comparison).
Qed.

End DecayHeightSheetDefect.

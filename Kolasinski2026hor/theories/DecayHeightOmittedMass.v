(** Kolasiński, Lemmas 9.16 and 9.24. Use the same comparison
    tangent in the missing-base estimate as in the tilt supremum. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology normedtype num_normedtype ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  AdjointUP InnerProductUP HilbertFormCompactness RealNormUP NormClassOneUP TangentConeUP EuclideanLebesgueDimensions MetricClosedBalls CoveringFamilyUP MetricSubsetBackground
  MeasureUP MeasureBasic MeasureAlmostUP MeasurePushforward MeasureDensity MeasureRestriction
  ContinuousRadonDensity SummableRealFunctionUP ExtendedPositivePower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement AllardLocalIntegralDensity AllardLocalWeightRegularity AllardMonotonicityDensity.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement MultilayerStatements.
From Menne2012 Require Import Lemma57Statement.
From MK2 Require Import Section8LemmaSetting Section8Lemma Section8HoleEstimate Section8GraphTangentAngle
  Section8FieldTiltMeasures HeightCylinderGeometry DecayExcess DecayOmittedMass.

From Federer Require Import FiniteCoordinates NormRegularity NormRegularityOperations NormRegularityLinearMaps
  NormFiniteLinearBound NormBoundedLinearTopology NormClassOneUP NormDifferentialLocal NormDifferentialUP
  NormDifferentialLinear NormDifferentialFiniteCalculus NormDifferentialArithmetic
  EuclideanRectangularAdjoint EuclideanHomOperator MeasureDensity MeasurePushforward
  MeasureBoundGraphEquivalence MeasureSubsetIntegral PartialZeroExtension SummableRealFunctionUP.
From MK2 Require Import DecayOmittedMassGeometry DecayHeightCutTilt DecayComparisonPlaneIdentification DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHeightOmittedMass.
Variables (R : realType) (k l Nb Q : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (U : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (f : X k -> menne_multiple_point_space (X l) Q) (v : E k -> E l).
Variables (s r Lambda delta gamma Gamma xi : R).
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation C := (menne_cylinder T (0:X n) r r%:E).
Local Notation B := (menne_3_15_bad_set mu variation (menne_local_tilt T V) C r gamma).
Local Notation A := (C `\` B).
Local Notation X0 := (@mk2_8_2_X R k l mu p A Q).
Local Notation rho := (((2:R)^+6)*s).
Local Notation comparison := (@mk2_closed_cylinder R n k T (0:X n) (8*rho) (8*rho)).
Local Notation Eopen := (@metric_open_ball R (X k) (0:X k) rho).
Local Notation projection := (fun z : X n => (p z : X k)).
Local Notation A0 := (@metric_open_ball R (X k) (0:X k) (64*rho)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation GA := (projection_grassmann R n k).
Local Notation proj F := (set_val (F : GA) : Hom (E n) (E n)).
Variables (D : E k -> Hom (E k) (E l)) (P : X k -> GA).
Local Notation w := (fun x : E k => j x+i (v x)).
Local Notation Dw x := (j+hom_comp i (D x)).
Local Notation Sigma := (w @` A0).
Local Notation tau := (fun z : X n => @mk2_plane_projection R n k (norm_tangent_cone (N n) Sigma (w (p z)))).
Local Notation tilt := (mk2_field_squared_tilt tau ambient comparison).
Local Notation f_tilt := (fun z : GB => @euclidean_operator_norm R n n (proj z.2-proj (P (p z.1)))).
Local Notation psi := (fine (@mk2_9_8_psi R k l U T (0:X n) (8*rho) V p A0 P)).
Local Notation GammaM := (menne2012_gamma7 R k Q).
Local Notation Delta := (((2:R)^+9)^+k*Num.max 1 GammaM*Gamma).
Local Notation good := (A `&` projection @^-1` X0).
Local Notation omitted := (measure_restrict mu (~` good)).
Local Notation cut := (@mk2_closed_cylinder R n k T (0:X n) rho (delta*rho) `&`
  [set z : X n | N k (p z) < rho]).

Theorem mk2_9_24_omitted_mass_from_same_tilt :
  (2 <= k)%N -> 0 < s -> (2:R)^+18*s < r -> delta <= 1 -> allard_local_varifold V ->
  variation U = 0%E -> comparison `<=` U -> mk2_8_2_projections T p q ->
  @mk2_8_2_s_conclusion R k l Nb Q Lambda delta gamma r r%:E T p U V f ->
  @mk2_8_2_s_hypotheses R k l Q Lambda delta r T mu X0 f ->
  @mk2_8_2_u_conclusion R k l Gamma gamma r r%:E T p q U V ->
  norm_class_all_orders (GN k) (GN l) A0 v ->
  (forall x, A0 x -> has_norm_differential (N k) (N l) A0 v x (D x)) ->
  (forall x y, A0 x -> A0 y -> N l (v x-v y) <= (Num.sqrt (8*k%:R))^-1*gamma*N k (x-y)) ->
  (forall x y, @metric_closed_ball R (X k) (0:X k) (8*rho) x ->
    proj (P x) y=y <-> range (Dw x) y) ->
  continuous (f_tilt : GB -> R^o) -> psi <= xi ->
  (Leb (Eopen `\` X0)+omitted cut <= (3*Delta*s^+k*xi^+2)%:E)%E.
Proof.
move=> dim s0 scale delta1 local_V stationary inside frame hole_est extra geometric smooth actual lip fixed cont tilt_bound.
have rho0 : 0 < rho by rewrite mulr_gt0 ?exprn_gt0 ?ltr0n.
have midpoint0 : 0 < 8*rho by rewrite mulr_gt0 ?ltr0n.
have wide_le : 8*rho < 64*rho by rewrite ltr_pM2r ?ltr_nat.
have in_base x : N k x <= 8*rho -> A0 x.
  move=> near; rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
  exact: le_lt_trans near wide_le.
have projected z : comparison z -> A0 (p z).
  move=> [parallel _]; apply: in_base.
  have nrm := (mk2_8_2_projections_norms frame z).1.
  by move: parallel; rewrite subr0 nrm.
have norm_j := @norm_finite_linear_bounded R (E k) (E n) (N k) (N n) (GN k) (GN n) k _ (@coordinate_basisP R k) j.
have norm_i := @norm_finite_linear_bounded R (E l) (E n) (N l) (N n) (GN l) (GN n) l _ (@coordinate_basisP R l) i.
have smooth_w t : norm_class (GN k) (GN n) A0 w t.
  apply: (@norm_class_add R (E k) (E n) (N k) (N n) (GN k) (GN n) A0 j (fun x => i (v x)) t).
  - apply: (@norm_class_linear R (E k) (E n) (N k) (N n) (GN k) (GN n) A0 j t _ norm_j).
    by move=> x near; exact: norm_differential_interior (actual x near).
  exact: (@norm_class_postcompose_linear R (E k) (E l) (E n) (N k) (N l) (N n)
    (GN k) (GN l) (GN n) A0 v i t norm_i (smooth t)).
have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have section_w x : A0 x -> p (w x)=x.
  by move=> _; rewrite (linD (hom_linear p)) pj pi0 addr0.
have diff_w x : A0 x -> has_norm_differential (N k) (N n) A0 w x (Dw x).
  move=> near.
  have linear_j := @norm_differential_linear R (E k) (E n) (N k) (N n) (GN k) (GN n)
    A0 x j (norm_differential_interior (actual x near)) norm_j.
  have post_i := @norm_differential_postcompose R (E k) (E l) (E n) (N k) (N l) (N n)
    (GN k) A0 v x (D x) i (actual x near) norm_i.
  exact: (norm_differential_add (GN n) linear_j post_i).
have agrees z : comparison z -> tau z=proj (P (p z)).
  move=> Cz.
  have base : @metric_closed_ball R (X k) (0:X k) (8*rho) (p z).
    have [parallel _] := Cz.
    have nrm := (mk2_8_2_projections_norms frame z).1.
    rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
    by move: parallel; rewrite subr0 nrm.
  exact: (@mk2_9_17_comparison_plane_is_tangent R k n A0 p w (p z) (Dw (p z)) (P (p z))
    (projected z Cz) smooth_w section_w (diff_w _ (projected z Cz)) (fun y => fixed _ y base)).
have eq_psi := @mk2_9_24_comparison_field_squared_tilt R k l U V T p (8*rho) A0 P
  tau inside projected agrees.
rewrite /psi eq_psi in tilt_bound.
have compact_C := @mk2_closed_cylinder_compact R n k T (0:X n) (8*rho) (8*rho).
pose Vc := @allard_local_base_cut R n k U V comparison.
have is_cut := @allard_local_base_cut_varifold R n k U V comparison local_V compact_C inside.
have squared_cont : continuous (fun z : GB => ((f_tilt z)^+2:R^o)).
  have e : (fun z : GB => ((f_tilt z)^+2:R^o))=(fun z : GB => (f_tilt z*f_tilt z:R^o)).
    by apply: funext=> z; rewrite expr2.
  by rewrite e=> z; exact: cvgM (cont z) (cont z).
have finite_cut := @continuous_radon_density_compact_finite R GB Vc (varifold_measure is_cut) (varifold_radon is_cut)
  (fun z : GB => ((f_tilt z)^+2:R^o)) squared_cont (pi @^-1` comparison)
  (@grassmann_bundle_point_proper R n k comparison compact_C).
have integral_transfer := @allard_local_base_cut_density_agreement R n k U V comparison (pi @^-1` comparison)
  (real_total_integrand (fun z : GB => ((f_tilt z)^+2:R^o))) local_V compact_C inside (fun _ hz => hz).
have same_measure : tilt =
    measure_with_density ambient (real_total_integrand (fun z : GB => ((f_tilt z)^+2:R^o))) (pi @^-1` comparison).
  rewrite /tilt /mk2_field_squared_tilt /measure_pushforward !measure_with_density_laws /measure_subset_upper_integral.
  apply: measure_upper_integral_graph_equivalent=> z value.
  case: (pselect ((pi @^-1` comparison) z))=> on_cyl.
  - by rewrite !(partial_function_zero_extension_on _ _ _ on_cyl) !real_total_integrand_graph
      /mk2_field_squared_tilt_weight (agrees z.1 on_cyl).
  by rewrite !(partial_function_zero_extension_off _ _ _ on_cyl).
have cut_measure := etrans same_measure (esym integral_transfer).
have tilt_finite : (tilt < +oo)%E by rewrite cut_measure; exact finite_cut.
have v_class := (norm_class_firstP (GN k) (GN l) A0 v).1 (smooth 1%N).
have adj_j : is_adjoint (@euclidean_inner_product R k) (@euclidean_inner_product R n) (hom_as_linear j) (hom_as_linear p).
  move=> x y; rewrite !hom_as_linearE (inner_symmetric (IP n) (j x)) euclidean_rectangular_adjoint_pairing.
  exact: (inner_symmetric (IP k) x (p y)).
have adj_i : is_adjoint (@euclidean_inner_product R l) (@euclidean_inner_product R n) (hom_as_linear i) (hom_as_linear q).
  move=> x y; rewrite !hom_as_linearE (inner_symmetric (IP n) (i x)) euclidean_rectangular_adjoint_pairing.
  exact: (inner_symmetric (IP l) x (q y)).
exact: (@mk2_9_16_canonical_omitted_mass R k l Nb Q U V T p q j i f A0 v s r Lambda delta gamma Gamma xi
  dim s0 scale delta1 local_V stationary inside hole_est extra geometric in_base v_class lip adj_j adj_i tilt_finite tilt_bound).
Qed.

End DecayHeightOmittedMass.

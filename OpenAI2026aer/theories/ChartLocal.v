(** OpenAI (2026), Lemma 2.2, blueprint lt:new-divergence.
    Tangent fields supported in a chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import SmoothCompactSet NormMetric NormBoundedLinearTopology
  LipschitzUP ClassOneCompactGlobalLipschitzRepresentative EuclideanJacobianMeasurable
  PartialFunctionUP MeasureUP MeasureSubsetIntegral SummableRealFunctionUP
  HausdorffMeasure EuclideanLebesgueDimensions EuclideanClosedSupportTubeNorm
  BorelRegularMeasureUP TopologicalBorel MeasureBasic CurrentMapDifferential
  EllipticClassOneTestSupport PartialFunctionBasic Jacobian.
From Simon1983 Require Import ChartVectorDivergenceIntegral.
From Federer Require Import CurrentClassOneCompactPlateau PartialFunctionPostcomposition
  NormDifferentialLocal.

From Federer Require Import NormClassZeroTopology NormDifferentialLinear
  NormDifferentialFiniteCalculus EuclideanDistributionMeasureContext
  EuclideanSubmanifoldUP RealSubsetIntegralGraph MeasureIntegralUP.
From Allard Require Import AllardFiniteTangentProjector.
From MK2 Require Import HeightCurvatureSecondForm.
From OpenAI2026aer Require Import ShapeTrace TangentTensor TensorDerivative LiftBlocks
  ChartDivergence.
From OpenAI2026aer Require Import ChartIntegral ChartCoordinates.
From Federer Require Import FiniteInnerSmoothCompactImage.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartLocal.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Ha := (@hausdorff_measure R Y m).
Variable K : set Y.
Variables (g : V -> V) (F : V -> Hom V V).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (ck : compact K) (ks : K `<=` S)
  (field : is_norm_class_one_field NV NV setT g F)
  (tang : forall y, S y -> norm_tangent_cone NV S y (g y))
  (off : forall y, S y -> ~ K y -> g y = 0).

(** Source for [aer_base_divergence]: blueprint lt:new-divergence,
    eq:lt:div:euclid. Extend the tangential divergence by zero. *)
Definition aer_base_divergence (y : V) :=
  if `[<S y>] then IP (F y) (tau y) else 0.

(** Source for [aer_base_derivative_off]: blueprint lt:new-divergence,
    following eq:lt:div:euclid. Only the restriction of g to S
    enters the support condition. *)
Lemma aer_base_derivative_off y :
  S y -> ~ K y -> forall v, F y (tau y v) = 0.
Proof.
move=> sy out v.
have ok : @open (real_norm_metric_space GV) (~` K).
  exact: (closed_openC (compact_closed (@metric_hausdorff R _)
    ((inner_norm_compact_topology_iff hB K).1 ck))).
have d0 := @norm_differential_constant R V V NV NV GV GV (~` K) y 0
  ((norm_domain_interior_neighbourhood GV _ y).2 (ok y out)).
exact: (@aer_relative_derivatives_agree R n S V NV GV g setT (~` K) g
  (fun _ => 0) y (F y) 0 sy (fun _ _ _ => erefl) off
  (norm_class_one_differential field I) d0 (tau y v)
  (@aer_tangent_range R n m S surface y v sy)).
Qed.

(** Source for [aer_base_divergence_off]: blueprint lt:new-divergence,
    following eq:lt:div:euclid. *)
Lemma aer_base_divergence_off y :
  ~ K y -> aer_base_divergence y = 0.
Proof.
move=> out; rewrite /aer_base_divergence; case: asboolP=> // sy.
have zero : hom_comp (F y) (tau y) = 0.
  apply: hom_ext=> v; rewrite hom_compE; exact: aer_base_derivative_off.
have proj := projection_grassmannP (aer_tangent_plane surface sy).
by rewrite -(@aer_tangent_planeE R n m S y surface sy) (allard_2_3_5 proj (F y)).2 (aer_tangent_planeE surface sy) zero linear0.
Qed.
(** Source for [aer_chart_local_divergence]: blueprint
    lt:new-divergence, eq:lt:div:euclid and the following paragraph.
    Use the forward chart to take K back to the parameter domain. *)
Theorem aer_chart_local_divergence :
  K `<=` W -> is_measure_integral Ha (real_total_integrand aer_base_divergence) 0%E.
Proof.
move=> kw; pose P := phi @` K.
have pa : P `<=` A.
  move=> _ [y ky <-]; exact: (norm_coordinate_forward_range chart (@kw _ ky)).
have image : psi @` P = K.
  apply/seteqP; split.
  - move=> _ [_ [y ky <-] <-].
    by rewrite (norm_coordinate_base_inverse chart (@ks _ ky) (@kw _ ky)).
  move=> y ky; exists (phi y); first by exists y.
  exact: (norm_coordinate_base_inverse chart (@ks _ ky) (@kw _ ky)).
have compactP : @compact [the topologicalType of X] P.
  have cf := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
  pose L := @Build_smooth_compact_set R V NV GV W K kw
    ((inner_norm_compact_topology_iff hB K).1 ck).
  have op y (wy : W y) := (norm_class_continuous cf wy).1.
  have [p [O [_ [co [_ [lip [cp [agree diff]]]]]]]] :=
    @class_one_compact_global_lipschitz_representative R n m W op L phi
      ((@norm_class_firstP R V E NV N GV GN W phi).1 cf).
  have same : P = p @` K.
    apply/seteqP; split=> _ [y ky <-]; exists y=> //;
      by rewrite (agree y (co y ky)).
  rewrite same; exact: (@inner_class_map_compact_image R V E _ _ hB hA p 1 K
    ((@norm_class_firstP R V E NV N GV GN setT p).2 cp) ck).
have [C [M [cc cm dc dm]]] := aer_chart_derivatives chart.
have cp := norm_class_lower (leqnSn 1) (norm_coordinate_class_backward chart).
have cg := (@norm_class_firstP R V V NV NV GV GV setT g).2 (ex_intro _ F field).
pose u := @aer_chart_field R m n psi C g.
pose w x := J (M x) *: u x.
pose f y := IP (F y) (tau y).
have onK y (ky : K y) : aer_base_divergence y = f y.
  by rewrite /aer_base_divergence (asboolT (@ks _ ky)).
apply: (@real_subset_integral_total R Y Ha K f aer_base_divergence 0%E
  onK aer_base_divergence_off).1.
rewrite -image.
apply: (@aer_chart_integral R m n A P psi M cp dm compactP pa w f).
- move=> x y px py eqn.
  by rewrite -(norm_coordinate_cancel chart (@pa _ px))
    -(norm_coordinate_cancel chart (@pa _ py)) eqn.
- exact: (@aer_chart_field_class R m n S W A phi psi chart C M cc cm dc dm g cg).
- move=> x ax out.
  have kx : ~ K (psi x).
    move=> kx; apply: out; exists (psi x)=> //; exact: (norm_coordinate_cancel chart ax).
  have sy := (norm_coordinate_backward_membership chart ax).1.
  by rewrite /w /u /aer_chart_field (@off _ sy kx) (lin0 (hom_linear _)) scaler0.
move=> x D ax dw.
have sy := (norm_coordinate_backward_membership chart ax).1.
rewrite /f -(@aer_tangent_planeE R n m S _ surface sy).
exact: (@aer_chart_divergence R m n S W A phi psi chart C M cc cm dc dm g cg tang
  x (F (psi x)) D (aer_tangent_plane surface sy) ax
  (norm_class_one_differential field I) dw (fun v tv => height_projector_fixed surface sy tv)).
Qed.
End ChartLocal.

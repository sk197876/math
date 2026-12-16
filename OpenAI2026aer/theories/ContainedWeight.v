(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    On an open part of the surface the weight determines the varifold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormMetric TangentConeUP EuclideanSubmanifoldUP
  ModuleQuotient GrassmannSubspaces GrassmannHomogeneousSpace GrassmannDimensionInclusion FiniteCoordinates
  HausdorffMeasure HausdorffClosedCoverAgreement SummableRealFunctionUP
  MeasureIntegralUP MeasureIntegralAlmostEquality HomInner NormRegularity NormDifferentialUP
  PartialFunctionUP PartialFunctionBasic MetricDensities MetricDensityZeroUnions
  MeasureApproximateTangentUP MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureNullModification MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelFunctionUP MetricSubsetBackground MeasureSupport MeasureSupportLaws RadonSupport.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardVarifolds AllardLocalVarifolds
  AllardRectifiableVarifolds AllardSetVarifold AllardRectifiableStructure AllardIntegralDensity
  AllardLocalVarifoldRestriction AllardLocalIntegralCut AllardCompactnessStatement
  AllardFiniteTangentProjector AllardLocalWeightRegularity AllardRectifiableSeries
  AllardBesicovitchMeasures AllardLocalVarifoldOpenRestriction AllardHomInnerProduct
  AllardLocalFirstVariation.
From OpenAI2026aer Require Import RealIntegrals WeightedStationarity ContainedTangent.

From Federer Require Import NormClassOneUP NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations InnerNormTopologyAdapters
  EuclideanClosedSupportTubeNorm HomInnerTrace.
From Allard Require Import AllardRadialSmoothLocalisation AllardOrthogonalProjectors.
From OpenAI2026aer Require Import ShapeTrace TangentTensor TensorDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContainedWeight.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation tangent := (@approximate_tangent_plane R n m).
Variable S : set X.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Hypothesis surface : @is_euclidean_submanifold R n m 2 S.
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cut := (@allard_local_base_cut R n m U V).
Hypotheses (mn : (m <= n)%N) (ou : open U) (integral : is_local_integral_varifold V).
Variable W : set X.
Hypotheses (ow : open W) (wu : W `<=` U) (sub : W `&` measure_support mu `<=` S).
Local Notation H := (@hausdorff_measure R X m).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).

(** Source for [aer_contained_varifold]: blueprint ce:constancy,
    first paragraph, and the definition of regularity in the
    introduction. The equality holds on arbitrary subsets. *)
Theorem aer_contained_varifold (M : set X) (c : R) :
  M `<=` S -> @is_locally_rectifiable_set R n m M ->
  (forall B, B `<=` W -> mu B = (c%:E * H (M `&` B))%E) ->
  forall A : set L, A `<=` pos @^-1` W ->
    V A = (c%:E * @set_varifold R n m M (inc @` A))%E.
Proof.
move=> ms rect weight A aw.
pose B := [set x : X | exists P : G, (set_val P : Hom E E) = tau x /\
    (inc @` A) ((x, P) : GB)].
have bw : B `<=` W.
  move=> x [P [_ [z az same]]].
  by have := aw z az; rewrite /preimage /= same.
have ae := aer_contained_tangent surface mn ou integral ow wu sub.
have h : V A = mu B.
  rewrite allard_local_weightE.
  apply: (measure_null_modification_value integral.1.1 ae)=> z good.
  have fixed (wz : W (pos z)) : T z = tau (pos z).
    by apply: contrapT=> fail; apply: good; split=> //; move=> [_ eqn].
  split.
  - move=> az; exists (inc z).2; split; first exact (fixed (aw z az)).
    by exists z=> //; case: (inc z).
  move=> bz; have same := fixed (bw (pos z) bz).
  have [P [px [v av vx]]] := bz.
  have eqn : P = (inc z).2 by apply: projection_grassmann_ext; rewrite px same.
  have -> : z = v by apply: val_inj; change (inc z = inc v); rewrite vx eqn; case: (inc z).
  exact av.
rewrite h (weight B bw) /set_varifold.
congr (_ * _)%E.
have mh := @hausdorff_measure_is_measure R X m.
have mr := measure_restrict_is_measure mh M.
have null : measure_restrict H M (~` S) = 0%E.
  rewrite /measure_restrict (_ : M `&` ~` S = set0); first exact: measure_empty.
  by apply/seteqP; split=> // x [mx ns]; exact: ns (ms _ mx).
apply: (measure_null_modification_value mh (set_approximate_tangent_plane_ae rect))=> x good.
have tangent_at (mx : M x) :
    exists P, partial_function_graph (tangent (measure_restrict H M)) x P.
  by apply: contrapT=> fail; apply: good.
split.
- move=> [mx [P [px ax]]]; split=> //.
  have [Q qx] := tangent_at mx; exists Q; split=> //.
  have -> : Q = P.
    by apply: projection_grassmann_ext; rewrite px; exact: (aer_contained_plane surface mr null (ms _ mx) qx).
  exact ax.
move=> [mx [P [px ax]]]; split=> //; exists P; split=> //.
exact: (aer_contained_plane surface mr null (ms _ mx) px).
Qed.
(** Source for [aer_tangential_divergence_agreement]: blueprint
    ce:constancy, extension of the tangent field to the ambient
    space. The trace depends only on the values on the surface. *)
Lemma aer_tangential_divergence_agreement (g u : E -> E) (D F : Hom E E) x :
  S x -> (forall y, S y -> W y -> g y = u y) ->
  has_norm_differential N N W g x D -> has_norm_differential N N W u x F ->
  IP D (tau x) = IP F (tau x).
Proof.
move=> sx agree dg du.
have same : hom_comp D (tau x) = hom_comp F (tau x).
  apply: hom_ext=> v; rewrite !hom_compE.
  exact: (@aer_relative_derivatives_agree R n S E N GN g W W g u x D F
    sx (fun _ _ _ => erefl) agree dg du (tau x v) (@aer_tangent_range R n m S surface x v sx)).
have proj := projection_grassmannP (aer_tangent_plane surface sx).
by rewrite -(aer_tangent_planeE surface sx) (allard_2_3_5 proj D).2
  (allard_2_3_5 proj F).2 (aer_tangent_planeE surface sx) same.
Qed.
(** Source for [aer_contained_stationarity]: blueprint ce:constancy,
    first display. Insert an ambient cut-off equal to one on the
    support of the restriction of the field to the surface. *)
Theorem aer_contained_stationarity (K : set X) (g : E -> E)
    (D : E -> Hom E E) (f : X -> R) :
  @allard_local_total_first_variation R n m U V U = 0%E ->
  compact K -> K `<=` W -> is_norm_class_one_field N N W g D ->
  (forall x, S x -> W x -> ~ K x -> g x = 0) ->
  (forall x, S x -> W x -> f x = IP (D x) (tau x)) ->
  (forall x, ~ W x -> f x = 0) ->
  is_measure_integral mu (real_total_integrand f) 0%E.
Proof.
move=> stationary ck kw smooth off trace zero.
have [chi [dchi [O [C [M [[oo [ko one]] [cc [cw cut0]] _ [smo _] _]]]]]] :=
  @allard_radial_smooth_localisation R n W K ow ck kw.
pose u x := chi x *: g x.
have cg := (@norm_class_firstP R E E N N GN GN W g).2 (ex_intro _ D smooth).
have cs := norm_class_open_restriction (fun x (_ : W x) => I)
  (fun x wx => (norm_class_continuous cg wx).1) (smo 1%N).
have cu := @norm_class_scalar_product R E E N N GN GN W chi g 1 cs cg.
have [F du] := (@norm_class_firstP R E E N N GN GN W u).1 cu.
have vanishes x (_ : W x) (out : ~ C x) : u x = 0 by rewrite /u (cut0 x out).1 scale0r.
have agree x (sx : S x) (wx : W x) : g x = u x.
  rewrite /u; case: (pselect (K x))=> kx.
  - by rewrite (one _ (ko x kx)) scale1r.
  by rewrite (off x sx wx kx) scaler0.
have test := aer_subdomain_stationarity ou integral.1 stationary ow wu cc cw cu
  (fun x wx => norm_class_one_differential du wx) vanishes.
apply: (@aer_real_pushforward R L V integral.1.1 X pos f 0).
apply: (measure_integral_almost_equal integral.1.1 test).
have ae := aer_contained_tangent surface mn ou integral ow wu sub.
apply: (measure_null_subset integral.1.1 _ ae)=> z bad.
have wz : W (pos z).
  apply: contrapT=> out; apply: bad; exists 0%E; split;
    by rewrite real_total_integrand_graph /aer_bundle_cut ?(asboolF out) ?(zero _ out).
split=> //; move=> [sx tz]; apply: bad.
exists (f (pos z))%:E; split; last exact/real_total_integrand_graph.
rewrite real_total_integrand_graph /aer_bundle_cut (asboolT wz) tz (trace _ sx wz).
by rewrite (aer_tangential_divergence_agreement sx agree
  (norm_class_one_differential smooth wz) (norm_class_one_differential du wz)).
Qed.
End ContainedWeight.

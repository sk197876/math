(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The reference divergence identity for a field defined on a
    neighbourhood of its relative support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates TangentConeUP NormCoordinateSystemUP NormMetric
  NormBoundedLinearTopology MeasureUP MeasureSubsetIntegral SummableRealFunctionUP
  HausdorffMeasure NormClassZeroTopology EuclideanSubmanifoldUP
  RealSubsetIntegralGraph MeasureIntegralUP.
From Allard Require Import AllardFiniteTangentProjector.
From MK2 Require Import HeightCurvatureSecondForm.
From OpenAI2026aer Require Import TangentTensor ChartLocal.
From mathcomp Require Import finmap.
From Federer Require Import CompactFiniteCover SubmanifoldCoordinateSystems
  SummableRealArithmetic NormDifferentialScalarProduct NormRegularityBilinear.
From Allard Require Import AllardRadialSmoothLocalisation.
From Federer Require Import NormDifferentialSubtraction LatticeL1ApproximationLaws
  InnerNormTopologyAdapters.
From Federer Require Import SmoothZeroExtension NormDifferentialLocal ContinuousMultilinearSealed.
From OpenAI2026aer Require Import BaseDivergence.

From Federer Require Import EuclideanClosedSupportTubeNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BaseLocal.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Variable S : set Y.
Hypothesis surface : @is_euclidean_submanifold R n m 2 S.
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Ha := (@hausdorff_measure R Y m).
Variables W K : set Y.
Hypotheses (ow : open W) (ck : compact K) (kw : K `<=` W) (ks : K `<=` S).
Variables (f : V -> V) (D : V -> Hom V V).
Hypotheses (field : is_norm_class_one_field NV NV W f D)
  (tang : forall y, S y -> W y -> norm_tangent_cone NV S y (f y))
  (off : forall y, S y -> W y -> ~ K y -> f y = 0).

(** Source for [aer_tangent_extension]: blueprint lt:new-divergence
    and in:frequency, eq:in:horizontalidentity. Localise by a
    smooth cutoff and extend by zero. *)
Lemma aer_tangent_extension :
  exists (g : V -> V) (G : V -> Hom V V),
    [ /\ is_norm_class_one_field NV NV setT g G,
      forall y, S y -> norm_tangent_cone NV S y (g y),
      forall y, S y -> ~ K y -> g y = 0 &
      forall y, K y -> G y = D y ].
Proof.
have [chi [dchi [O [C [M [[oo [ko one]] [cc [cw cut]] _ [smo _] _]]]]]] :=
  @allard_radial_smooth_localisation R n W K ow ck kw.
pose u y := chi y *: f y.
have cf := (@norm_class_firstP R V V NV NV GV GV W f).2 (ex_intro _ _ field).
have cs := norm_class_open_restriction (fun y (_ : W y) => I)
  (fun y wy => (norm_class_continuous cf wy).1) (smo 1%N).
have cu := @norm_class_scalar_product R V V NV NV GV GV W chi f 1 cs cf.
have cl := compact_closed (@metric_hausdorff R _) ((inner_norm_compact_topology_iff hB C).1 cc).
have zero y (_ : W y) (ny : ~ C y) : u y = 0 by rewrite /u (cut y ny).1 scale0r.
pose g := norm_zero_extended_function W u.
have cg : norm_class GV GV setT g 1%N.
  exact (norm_class_higher_zero_extension GV
    (fun j => @ContinuousMultilinear.laws R j V V NV NV GV GV) cl cw zero cu).
have [G dg] := (@norm_class_firstP R V V NV NV GV GV setT g).1 cg.
have out y (ny : ~ W y) : g y = 0 := norm_zero_extended_function_off u ny.
exists g,G; split=> //.
- move=> y sy.
  have fixed : tau y (g y) = g y.
    case: (pselect (W y))=> wy.
    - by rewrite /g (norm_zero_extended_function_on _ wy) /u
        (linZ (hom_linear _)) (height_projector_fixed surface sy (tang sy wy)).
    by rewrite (out y wy) (lin0 (hom_linear _)).
  by rewrite -fixed; exact: aer_tangent_range.
- move=> y sy ny; case: (pselect (W y))=> wy; last exact: out.
  by rewrite /g (norm_zero_extended_function_on _ wy) /u (off sy wy ny) scaler0.
move=> y ky.
pose A := O `&` W.
have oa : open A := openI oo ow.
have ay : A y := conj (@ko y ky) (@kw y ky).
have interior := (norm_domain_interior_neighbourhood GV A y).2
  ((inner_norm_openP hB A).1 oa y ay).
have agree x (ax : A x) : g x = f x.
  by rewrite /g (norm_zero_extended_function_on _ ax.2) /u (one x ax.1) scale1r.
have d1 := norm_differential_restrict (fun x (_ : A x) => I)
  interior (norm_class_one_differential dg I).
have d2 := norm_differential_restrict (fun x (ax : A x) => ax.2)
  interior (norm_class_one_differential field ay.2).
exact: (norm_differential_unique GV GV (norm_differential_domain_agreement GV agree d1) d2).
Qed.
(** Source for [aer_local_divergence]: blueprint in:frequency,
    the reference identity preceding eq:in:horizontalidentity.
    The integrand vanishes outside the compact subset K of S. *)
Theorem aer_local_divergence (j : Y -> R) :
  (forall y, K y -> j y = IP (D y) (tau y)) ->
  (forall y, ~ K y -> j y = 0) ->
  is_measure_integral Ha (real_total_integrand j) 0%E.
Proof.
move=> on outside.
have [g [G [dg tg zg same]]] := aer_tangent_extension.
have total := aer_base_divergence_integral surface ck ks dg tg zg.
move: total; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> y.
case: (pselect (K y))=> ky.
- by rewrite /aer_base_divergence (asboolT (@ks _ ky)) (same y ky) (on y ky).
rewrite (outside y ky).
exact: (aer_base_divergence_off surface ck dg zg ky).
Qed.
End BaseLocal.

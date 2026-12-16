(** OpenAI (2026), Lemma 2.7. Compose a scalar test with
    a linear function of height. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom Bilinear HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightProjectorPairings.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

From Federer Require Import NormRegularityOperations NormDifferentialLocal
  NormDifferentialArithmetic ContinuousOperatorUP NormOperatorNormUP
  EuclideanHomOperator InnerNormInequalities TangentConeUP RealNormUP
  NormRegularityBilinear ProductInnerDifferential NormDifferentialDirectional.
From Allard Require Import AllardFiniteTangentProjector.
From MK2 Require Import HeightNearestIdentity.
From OpenAI2026aer Require Import OperatorCalculus NearestDifferential
  ShapeTrace ShapeBound HeightVectorBounds RadialProjection ReferenceWeight TiltBlock
  MultiplierLength HeightCoordinates HeightFrame.
From Federer Require Import NormDifferentialLinear NormBoundedLinearTopology
  BorelContinuousRegion TopologicalBorel BorelFunctionUP.
From Allard Require Import AllardSliceProfile.
From OpenAI2026aer Require Import BundleCut ScalarOrder SmoothHalfline.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightComposition.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable S : set X.
Variable U : set X.
Variable k : R.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation F := (fun z : L => p (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.

Variable j : nat.
Local Notation A := (R_n R j).
Local Notation hA := (@euclidean_inner_productP R j).
Local Notation NA := (inner_norm hA).
Local Notation GA := (inner_norm_real_norm hA).
Local Notation G := (Hom E A).
Local Notation ON := (@euclidean_operator_norm R n j).
Local Notation GO := (@euclidean_operator_norm_is_norm R n j).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R n j)).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation plane := (fun z : L => (inc z).2).
Local Notation T := (fun z : L => (set_val (plane z) : H)).
Local Notation e := (aer_tube_tilt tube).
Local Notation h := (fun q : E => q-p q).
Variables (K : set X) (curved : bool) (Xi : E -> J) (D : E -> H).
Local Notation weight := (@aer_tube_weight R n m S U Xi D curved).
Local Notation en := (fun z : L => e z + weight z).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GR := (scalar_absolute_value_norm R).
Variables (g : E -> A) (Y : E -> G) (C : R).
Hypotheses (dy : is_norm_class_one_field N NA U g Y)
  (hg : aer_horizontal_height tube K curved Xi D Y C).
Variables (l : Hom A R^o) (L0 : R).
Hypotheses (ln : 0 <= L0) (bound : forall x, `|l x| <= L0*NA x).
Variables f df : R -> R.
Hypothesis sf : allard_slice_smooth f df.
Local Notation h0 := (fun q : E => f (l (g q))).
Local Notation h1 := (fun q : X => if pselect (U q) then h0 q else 0).

(** Source for [aer_height_composition]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The extension off U permits
    the use of the Borel area formula. The derivative is taken
    only on U. *)
Lemma aer_height_composition :
  exists Du : E -> Hom E R^o,
    [ /\ is_borel_function (h1 : X -> line),
      is_norm_class_one_field N abs U h1 Du &
      forall q v, U q -> Du q v = l (Y q v) * df (l (g q)) ].
Proof.
have cg := (@norm_class_firstP R E A N NA GN GA U g).2 (ex_intro _ _ dy).
have bl : norm_bounded_linear NA abs l by exists L0.
have inside (x : A) : @norm_domain_interior R A NA setT x.
  by exists 1; split=> //; exact: ltr01.
have cl := @norm_class_linear R A R^o NA abs GA GR setT l 1 (fun x _ => inside x) bl.
have h := @norm_class_compose_on R E A R^o N NA abs GN GA GR U setT g l 1
  (fun _ _ => I) cg cl.
have cf := @norm_class_compose_on R E R^o R^o N abs abs GN GR GR U setT _ f 1
  (fun _ _ => I) h (sf.1 1%N).
have agree q (uq : U q) : h0 q = h1 q by rewrite /=; case: pselect.
have ct q (uq : U q) : {for q, continuous (h0 : X -> line)}.
  exact (aer_scalar_continuous_at (norm_class_continuous cf) uq).
have ch : norm_class GN GR U h1 1%N :=
  @norm_class_domain_agreement R E R^o N abs GN GR U h0 h1 1 agree cf.
have [Du du] := (@norm_class_firstP R E R^o N abs GN GR U h1).1 ch.
exists Du; split=> //.
- exact (@borel_continuous_region_extension X line U h0 0
    (open_borel_set (aer_tube_open tube)) ct).
move=> q v uq.
have dl := @norm_differential_linear R A R^o NA abs GA GR setT (g q) l (inside _) bl.
have dg := norm_class_one_differential dy uq.
have d1 := @norm_differential_compose_on R E A R^o N NA abs GN GA GR U setT g l q _ _
  (fun _ _ => I) dg dl.
have d2 := @norm_differential_compose_on R E R^o R^o N abs abs GN GR GR U setT _ f q _ _
  (fun _ _ => I) d1 (sf.2 _).
have eqn := norm_differential_unique GN GR (norm_class_one_differential du uq)
  (@norm_differential_domain_agreement R E R^o N abs GN U h0 h1 q _ agree d2).
by rewrite eqn.
Qed.
(** Source for [aer_height_multiplier]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The three factors come from
    the scalar test, the linear form and the height coordinates. *)
Theorem aer_height_multiplier (B0 : R) :
  (forall x, 0 <= f x <= 1) -> 0 <= B0 -> (forall x, `|df x| <= B0) ->
  exists (u : X -> line) (Du : E -> Hom E R^o),
    [ /\ is_borel_function u, forall x, 0 <= u x <= 1,
      forall x, U x -> u x = f (l (g x)), is_norm_class_one_field N abs U u Du &
      aer_horizontal_multiplier tube Xi K D curved Du (B0*L0*C) ].
Proof.
move=> unit bn bd.
have [Du [bu du rule]] := aer_height_composition.
exists h1,Du; split=> //.
- by move=> x; case: (pselect (U x))=> ux //=; rewrite lexx ler01.
- by move=> x ux; case: (pselect (U x)).
move=> z v kz fixed.
rewrite (rule _ _ (set_valP z)) normrM mulrC.
have hy := @hg z v kz fixed.
have le := le_trans (@bound (Y (pos z) (T z v))) (ler_wpM2l ln hy).
apply: (le_trans (ler_pM (normr_ge0 _) (normr_ge0 _) (bd _) le)).
by rewrite !mulrA.
Qed.
End HeightComposition.

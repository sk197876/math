(** OpenAI (2026), Lemma 2.7. The contribution of the
    derivative of the normal frame to the horizontal test. *)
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
  MultiplierLength HeightCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightFrame.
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
Variable W : set X.
Variables (Z : E -> G) (DZ : E -> Hom E G).
Hypotheses (sw : S `<=` W) (dz : is_norm_class_one_field N ON W Z DZ).
Variable P : E -> H.
Hypothesis dp : is_norm_class_one_field N N U p P.
Variables (K : set X) (C : R) (curved : bool).
Local Notation c := (if curved then C else (0:R)).
Hypotheses (cn : 0 <= C) (frame : aer_frame_estimates S Z DZ K C curved).
Variables (Xi : E -> J) (D : E -> H).
Local Notation weight := (@aer_tube_weight R n m S U Xi D curved).
Local Notation height := (aer_height_coordinates S Z).
Local Notation en := (fun z : L => e z + weight z).

(** Source for [aer_height_frame_weight]: blueprint lt:config,
    eq:lt:multiplier-oscillation. In the flat case the frame
    derivative vanishes and the argument needs no height
    estimate in terms of the reference weight. *)
Lemma aer_height_frame_weight z :
  c * N (h (pos z)) <= C * Num.sqrt (weight z).
Proof.
rewrite /aer_tube_weight /aer_reference_weight.
case: curved; last by rewrite mul0r sqrtr0 mulr0.
apply: (ler_wpM2l cn).
rewrite -{1}(ger0_norm (inner_norm_nonnegative hB _)) -sqrtr_sqr.
apply: ler_wsqrtr.
by rewrite -addrA lerDl addr_ge0 ?sqr_ge0.
Qed.

(** Source for [aer_height_frame_term]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The norm of the differential
    of the projection is at most two. *)
Lemma aer_height_frame_term (z : L) (v : E) :
  K (F z) -> NA (DZ (F z) (P (pos z) (T z v)) (h (pos z))) <=
    2*C*Num.sqrt (weight z)*N v.
Proof.
move=> kz.
have uq : U (pos z) := set_valP z.
have pv := aer_nearest_tangent tube (norm_class_one_differential dp uq) (T z v).
apply: (le_trans (aer_frame_differential frame kz pv (h (pos z)))).
have near := le_trans (aer_nearest_lengths tube dp (T z v) uq).1
  (ler_wpM2l (ler0n R 2) (aer_projected_length (plane z) v)).
have posc : 0 <= c by case: curved.
rewrite mulrAC.
apply: (le_trans (ler_pM (mulr_ge0 posc (inner_norm_nonnegative hB _))
  (inner_norm_nonnegative hB _) (aer_height_frame_weight z) near)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
(** Source for [aer_horizontal_height]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The bound will be used for
    every linear function of height. *)
Definition aer_horizontal_height (Y : E -> G) (B0 : R) :=
  forall (z : L) (v : E), K (F z) -> tau (F z) v = v ->
    NA (Y (pos z) (T z v)) <= B0*Num.sqrt (en z)*N v.

(** Source for [aer_height_frame]: blueprint lt:config,
    eq:lt:multiplier-oscillation. Combine the two contributions
    to the derivative in physical coordinates. *)
Theorem aer_height_frame :
  exists Y : E -> G, is_norm_class_one_field N NA U height Y /\
    aer_horizontal_height Y (2*C+1).
Proof.
have [Y [dy rule]] := aer_height_coordinates_field tube sw dz dp.
exists Y; split=> // z v kz fixed.
rewrite (rule _ _ (set_valP z)).
apply: (le_trans (inner_norm_triangle hA _ _)).
have t1 := aer_height_frame_term v kz.
have t2 := aer_height_normal_response tube dp frame kz fixed.
apply: (le_trans (lerD t1 t2)).
have wn := @aer_tube_weight_nonnegative R n m S U Xi D curved z.
have en0 := aer_tube_tilt_nonnegative tube z.
have le : e z <= en z by rewrite lerDl.
have lw : weight z <= en z by rewrite lerDr.
rewrite [(2*C+1)*_]mulrDl mul1r [(_ + _) * N v]mulrDl.
have vn := inner_norm_nonnegative hB v.
exact (lerD (ler_wpM2r vn (ler_wpM2l (mulr_ge0 (ler0n R 2) cn) (ler_wsqrtr lw)))
  (ler_wpM2r vn (ler_wsqrtr le))).
Qed.
End HeightFrame.

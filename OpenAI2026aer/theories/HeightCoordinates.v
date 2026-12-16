(** OpenAI (2026), Lemma 2.7. Differentiate the physical
    height in a normal frame along the reference surface. *)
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
  MultiplierLength.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightCoordinates.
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

(** Source for [aer_height_coordinates]: blueprint st:setting,
    eq:st:coordinates. Here Z is the transpose of the frame
    written as a function of the point on the surface. *)
Definition aer_height_coordinates (q : E) := Z (p q) (h q).

(** Source for [aer_height_coordinates_field]: blueprint lt:config,
    eq:lt:multiplier-oscillation. In the derivative of Z only
    the restriction of DZ to tangent vectors occurs. *)
Theorem aer_height_coordinates_field :
  exists Y : E -> G, is_norm_class_one_field N NA U aer_height_coordinates Y /\
    forall q v, U q ->
      Y q v = DZ (p q) (P q v) (h q) + Z (p q) (v-P q v).
Proof.
have into q (uq : U q) := @sw _ (aer_tube_range tube uq).
have [cp ch] := aer_nearest_class_one tube.
have cz := (@norm_class_firstP R E G N ON GN GO W Z).2 (ex_intro _ _ dz).
have cc := @norm_class_compose_on R E E G N N ON GN GN GO U W p Z 1 into cp cz.
have cy := @aer_class_apply R E A N NA GN GA ON GO op E N GN U _ _ _ cc ch.
have [Y dy] := (@norm_class_firstP R E A N NA GN GA U aer_height_coordinates).1 cy.
exists Y; split=> // q v uq.
have df := norm_class_one_differential dp uq.
have dc := @norm_differential_compose_on R E E G N N ON GN GN GO U W p Z q
  (P q) (DZ (p q)) into df (norm_class_one_differential dz (into q uq)).
have dh := @mk2_height_displacement_differential R n (closure S) U q (P q) df.
have [D [dd rule]] := @aer_apply_differential R E A N NA GN GA ON GO op
  E N GN U _ _ _ _ _ dc dh.
have eq := norm_differential_unique GN GA (norm_class_one_differential dy uq) dd.
by rewrite eq rule.
Qed.
(** Source for [aer_height_tilt_length]: blueprint lt:config,
    eq:lt:multiplier-oscillation. A tangent vector differs
    from its projection on the varifold plane by at most
    the square root of the tilt times its length. *)
Lemma aer_height_tilt_length (z : L) (v : E) :
  tau (F z) v = v -> N (v-T z v) <= Num.sqrt (e z)*N v.
Proof.
move=> fixed.
pose S0 := aer_tangent_plane (aer_tube_manifold tube)
  (@aer_tube_range R n m S U k tube (pos z) (set_valP z)).
have fixv : set_val S0 v = v := fixed.
have sq := (aer_radial_defect_tilt (plane z) fixv).1.
have bound : (N (v-T z v))^+2 <= e z*(N v)^+2 by rewrite inner_norm_sqr.
have le := ler_wsqrtr bound.
by rewrite sqrtr_sqr (ger0_norm (inner_norm_nonnegative hB _))
  (@sqrtrM R _ _ (aer_tube_tilt_nonnegative tube z))
  sqrtr_sqr (ger0_norm (inner_norm_nonnegative hB _)) in le.
Qed.
Variables (K : set X) (C : R) (curved : bool).
Local Notation c := (if curved then C else (0:R)).

(** Source for [aer_frame_estimates]: blueprint st:setting,
    eq:st:gauge, eq:st:chart-bound. Only the derivative along
    the surface is bounded. In the flat case take a constant
    normal frame. *)
Record aer_frame_estimates : Prop := {
  aer_frame_normal : forall y, K y -> forall v, Tan y v -> Z y v = 0;
  aer_frame_contraction : forall y, K y -> forall v, NA (Z y v) <= N v;
  aer_frame_differential : forall y, K y -> forall v, Tan y v ->
    forall w, NA (DZ y v w) <= c*N v*N w
}.

Hypothesis frame : aer_frame_estimates.

(** Source for [aer_height_normal_response]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The image of the differential
    of the nearest point projection is tangent to the surface. *)
Lemma aer_height_normal_response (z : L) (v : E) :
  K (F z) -> tau (F z) v = v ->
  NA (Z (F z) (T z v-P (pos z) (T z v))) <= Num.sqrt (e z)*N v.
Proof.
move=> kz fixed.
have uq : U (pos z) := set_valP z.
have pv := aer_nearest_tangent tube (norm_class_one_differential dp uq) (T z v).
have hv : Tan (F z) v.
  by rewrite -fixed; exact (aer_tangent_range (aer_tube_manifold tube) v
    (aer_tube_range tube uq)).
have zv := aer_frame_normal frame kz hv.
rewrite (linB (hom_linear _)) (aer_frame_normal frame kz pv) subr0.
have test := aer_frame_contraction frame kz (v-T z v).
rewrite (linB (hom_linear _)) zv sub0r inner_normN in test.
exact (le_trans test (aer_height_tilt_length fixed)).
Qed.
End HeightCoordinates.

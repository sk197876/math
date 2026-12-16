(** OpenAI (2026), Lemma 2.10. Estimates for the adjoint frame. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLocal ProductInnerDifferential NormBoundedLinearTopology
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormCoordinateSystemUP NormCoordinateTangent ContinuousOperatorUP
  NormOperatorNormUP NormRegularityBilinear TangentConeUP EuclideanSubmanifoldUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormalConeUP MetricSubsetBackground
  EuclideanRectangularAdjoint CoareaAdjointBound AdjointLaws.
From Allard Require Import AllardFiniteTangentProjector.
From OpenAI2026aer Require Import ChartCoordinates GaussianCoordinates HeightCoordinates
  HeightFrame HeightGauge NormalFrame NormalFrameDual.
From MK2 Require Import HeightNearestIdentity HeightCurvatureSecondForm HeightProjectorPairings.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalFrameTransfer.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation J := (Hom T V).
Variables (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V)
  (C : V -> Hom V T) (M E : T -> J) (F : T -> Hom V T) (l d : R).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation GJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation patch := (psi @` K).
Hypothesis geo : aer_gaussian_chart S W A K phi psi C M E F l d.
Local Notation chart := (aer_gaussian_coordinates geo).
Local Notation ck := (aer_gaussian_compact geo).
Local Notation ka := (aer_gaussian_domain geo).
Variable j : nat.
Local Notation Z0 := (R_n R j).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation BZ := (@euclidean_inner_product R j).
Local Notation NZ := (inner_norm hZ).
Local Notation GZ := (inner_norm_real_norm hZ).
Local Notation ZH := (Hom V Z0).
Local Notation ZN := (@euclidean_operator_norm R n j).
Local Notation ZG := (@euclidean_operator_norm_is_norm R n j).
Local Notation ZV := (Hom Z0 V).
Local Notation oz := (@euclidean_operator_norm R j n).
Local Notation gz := (@euclidean_operator_norm_is_norm R j n).
Local Notation Nor y := (inner_normal_cone N B S y).
Local Notation adj := (@euclidean_rectangular_adjoint R j n).
Local Notation trp := (@aer_normal_transpose R j n).
Variable curved : bool.
Hypothesis surface : @is_euclidean_submanifold R n m 2 S.
Variables (I0 : V -> ZV) (DI0 : V -> Hom V ZV) (C0 : R).
Local Notation c := (if curved then C0 else 0).
Local Notation Z := (fun x : V => adj (I0 x)).
Local Notation DZ := (fun x : V => hom_comp trp (DI0 x)).
Hypothesis cn : 0 <= C0.
Hypothesis normal : forall x, S x -> W x -> forall v, tau x (I0 x v) = 0.
Hypothesis onto : forall x, patch x -> forall w, Nor x w -> exists v, I0 x v = w.
Hypothesis iso : forall x, patch x -> forall v w, B (I0 x v) (I0 x w) = BZ v w.
Hypothesis bound : forall x, patch x -> forall a, Tan x a ->
  forall v, N (DI0 x a v) <= c*N a*NZ v.
Hypothesis connection : forall x, patch x -> forall a, Tan x a ->
  forall v, NZ (Z x (DI0 x a v)) <= c * l*N a*NZ v.

(** Source for [aer_normal_forward_frame]: blueprint eq:st:gauge.
    The coordinate map is the adjoint of the given injection. *)
Lemma aer_normal_forward_frame :
  aer_normal_frame S W K psi curved Z C0 I0 DI0.
Proof.
constructor=> // x px v w.
exact (esym (euclidean_rectangular_adjoint_pairing (I0 x) v w)).
Qed.

(** Source for [aer_normal_dual_gauge]: blueprint eq:st:chart-bound,
    eq:st:gauge-bound. Passing to the adjoint preserves both
    operator bounds. The sharper bound applies to the restriction
    of the derivative to the normal space. *)
Theorem aer_normal_dual_gauge :
  aer_height_gauge S K psi l curved Z DZ C0.
Proof.
have pos : 0 <= c by case: curved.
have len x (px : patch x) v := aer_normal_frame_length aer_normal_forward_frame px v.
constructor=> //.
- constructor.
  + move=> x px a ta.
    have sx := (aer_gaussian_patch geo).2 _ px.
    have wx : W x.
      have [y ky eqn] := px.
      by rewrite -eqn; exact (norm_coordinate_backward_membership chart (ka ky)).2.
    apply: (inner_vectors_ext hZ)=> v.
    rewrite euclidean_rectangular_adjoint_pairing (bil0r (inner_bilinear hZ))
      -(height_projector_fixed surface sx ta)
      -(@mk2_4_2_tangent_projector_self_adjoint R n m S x surface sx).
    by rewrite (@normal x sx wx) (bil0l (inner_bilinear hB)).
  + move=> x px w.
    have high v : N (I0 x v) <= 1 * NZ v by rewrite (len x px) mul1r.
    by have := @euclidean_rectangular_adjoint_bound R j n (I0 x) 1 ler01 high w;
      rewrite mul1r.
  move=> x px a ta w; rewrite hom_compE aer_normal_transposeE.
  exact (@euclidean_rectangular_adjoint_bound R j n (DI0 x a) _
    (mulr_ge0 pos (inner_norm_nonnegative hB a)) (@bound x px a ta) w).
move=> x px a ta w nw.
have [v <-] := @onto x px w nw.
rewrite hom_compE aer_normal_transposeE (len x px).
exact (@aer_normal_dual_connection R j n (I0 x) (DI0 x a) _
  (mulr_ge0 (mulr_ge0 pos (ltW (aer_gaussian_scale geo))) (inner_norm_nonnegative hB a))
  (@connection x px a ta) v).
Qed.
End NormalFrameTransfer.

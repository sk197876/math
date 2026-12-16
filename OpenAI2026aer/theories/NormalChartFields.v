(** OpenAI (2026), Lemma 2.10. The two ambient representatives of the frame. *)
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
  HeightFrame HeightGauge NormalFrame NormalFrameDual NormalFrameLocal NormalFrameTransfer
  NormalCoordinateFrame.
From MK2 Require Import HeightNearestIdentity HeightCurvatureSecondForm HeightProjectorPairings.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalChartFields.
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
Variables (k : R) (G : T -> ZV) (DG : T -> Hom T ZV).
Local Notation kc := (if curved then k else 0).
Local Notation composite := (fun x : V => G (phi x)).
Local Notation D1 := (fun x : V => hom_comp (DG (phi x)) (C x)).
Hypotheses (kn : 0 <= k)
  (chartframe : aer_coordinate_normal_frame S A K psi l curved k G DG).
Local Notation C0 := (@aer_normal_frame_constant R k).
Local Notation c := (if curved then C0 else 0).

(** Source for [aer_normal_chart_fields]: blueprint eq:st:gauge,
    eq:st:gauge-bound and eq:lt:normal-error. Localise the forward
    frame on the ambient space and take its adjoint. The cutoff
    preserves the normal range condition away from the working
    set, where isometry is not needed. *)
Theorem aer_normal_chart_fields :
  exists (I0 : V -> ZV) (DI0 : V -> Hom V ZV) (Z : V -> ZH) (DZ : V -> Hom V ZH),
    [ /\ is_norm_class_one_field N oz setT I0 DI0,
      is_norm_class_one_field N ZN setT Z DZ,
      aer_normal_frame S W K psi curved Z C0 I0 DI0,
      aer_height_gauge S K psi l curved Z DZ C0 &
      forall y, K y -> I0 (psi y) = G y /\ Z (psi y) = adj (G y) ].
Proof.
have kw : patch `<=` W.
  move=> _ [y ky <-]; exact (norm_coordinate_backward_membership chart (ka ky)).2.
have localfield := aer_coordinate_normal_differential geo chartframe.
have [I0 [DI0 [dd agree scale]]] :=
  @aer_normal_frame_localisation R n ZV oz gz W patch composite D1
    (aer_gaussian_neighbourhood geo) (aer_gaussian_patch geo).1 kw localfield.
have normal x (sx : S x) (wx : W x) v : tau x (I0 x v) = 0.
  have [b eqn] := scale x.
  have ax := norm_coordinate_forward_range chart wx.
  have nx : Nor x (G (phi x) v).
    have rng := aer_coordinate_normal_range chartframe ax.
    rewrite (norm_coordinate_base_inverse chart sx wx) in rng.
    by rewrite -rng; exists v.
  by rewrite eqn (linZ (hom_eval_linear _)) (linZ (hom_linear _))
    (mk2_height_normal_in_projector_kernel surface sx nx) scaler0.
have atK y (ky : K y) : I0 (psi y) = G y.
  have px : patch (psi y) by exists y.
  by rewrite (agree _ px).1 (norm_coordinate_cancel chart (ka ky)).
have onto x (px : patch x) w (nw : Nor x w) : exists v, I0 x v = w.
  have [y ky eqn] := px.
  rewrite -eqn -(aer_coordinate_normal_range chartframe (ka ky)) in nw.
  have [v _ ev] := nw.
  by rewrite -eqn (atK _ ky); exists v.
have iso x (px : patch x) v w : B (I0 x v) (I0 x w) = BZ v w.
  have [y ky eqn] := px.
  by rewrite -eqn (atK _ ky) (aer_coordinate_normal_isometry chartframe (ka ky)).
have bounds x (px : patch x) a (ta : Tan x a) v :
    N (DI0 x a v) <= c*N a*NZ v /\
    NZ (adj (I0 x) (DI0 x a v)) <= c * l*N a*NZ v.
  rewrite (agree _ px).1 (agree _ px).2.
  exact (aer_coordinate_normal_estimates geo kn chartframe px ta v).
have cn : 0 <= C0.
  by rewrite /aer_normal_frame_constant mulr_ge0 ?ler0n // le_max kn.
exists I0,DI0,(fun x => adj (I0 x)),(fun x => hom_comp trp (DI0 x)).
split; first exact dd.
- exact (aer_normal_dual_field dd).
- exact (@aer_normal_forward_frame R m n S W K psi j curved I0 DI0 C0 normal iso
    (fun x px a ta v => (bounds x px a ta v).1)).
- exact (@aer_normal_dual_gauge R m n S W A K phi psi C M E F l d geo j curved surface
    I0 DI0 C0 cn normal onto iso (fun x px a ta v => (bounds x px a ta v).1)
    (fun x px a ta v => (bounds x px a ta v).2)).
by move=> y ky; rewrite (atK _ ky).
Qed.
End NormalChartFields.

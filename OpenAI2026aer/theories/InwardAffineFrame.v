(** OpenAI (2026), Lemma 8.1. The normal frame along the new parameters. *)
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
  HeightFrame HeightGauge NormalFrame NormalFrameDual NormalCoordinateFrame InwardAffine.
From MK2 Require Import HeightNearestIdentity HeightCurvatureSecondForm HeightProjectorPairings.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardAffineFrame.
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
Variables (S : set X) (A : set Y) (psi : T -> V) (a : T) (k : R).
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
Variables (G : T -> ZV) (DG : T -> Hom T ZV).
Local Notation kc := (if curved then k else 0).
Variables (P Q : Hom T T).
Hypothesis change : @aer_inward_change R T NT P Q.
Local Notation T0 := (aer_inward_affine a P).
Local Notation A0 := (T0 @^-1` A).
Local Notation psi0 := (fun y : T => psi (T0 y)).
Local Notation G0 := (fun y : T => G (T0 y)).
Hypotheses (kn : 0 <= k) (dg : is_norm_class_one_field NT oz A G DG)
  (image : forall y, A y -> range (G y) = Nor (psi y))
  (iso : forall y, A y -> forall v w, B (G y v) (G y w) = BZ v w)
  (bound : forall y, A y -> forall u v, N (DG y u v) <= kc*NT u*NZ v)
  (connection : forall y, A y -> forall u v,
    NZ (adj (G y) (DG y u v)) <= kc^+2*NT y*NT u*NZ v).


(** Source for [aer_inward_affine_frame_class]: blueprint eq:st:frame-class.
    Composition with the new parameters preserves the full
    order of differentiability. *)
Lemma aer_inward_affine_frame_class h :
  norm_class GT gz A G h -> norm_class GT gz A0 G0 h.
Proof.
exact (@aer_inward_preimage_class R T ZV NT oz GT gz a P Q change A G h).
Qed.

(** Source for [aer_inward_affine_frame]: blueprint eq:st:gauge,
    eq:st:chart-bound and eq:st:gauge-bound. The frame composed
    with the affine map is orthonormal. The connection estimate
    still refers to distance from the original centre. *)
Theorem aer_inward_affine_frame :
  exists D0 : T -> Hom T ZV,
    [ /\ is_norm_class_one_field NT oz A0 G0 D0,
      (forall y, A0 y -> range (G0 y) = Nor (psi0 y)),
      (forall y, A0 y -> forall v w, B (G0 y v) (G0 y w) = BZ v w),
      (forall y, A0 y -> forall u v, N (D0 y u v) <= (6/5)*kc*NT u*NZ v) &
      (forall y, A0 y -> forall u v,
        NZ (adj (G0 y) (D0 y u v)) <= (6/5)*kc^+2*NT (T0 y)*NT u*NZ v) ].
Proof.
have cg := (@norm_class_firstP R T ZV NT oz GT gz A G).2 (ex_intro _ DG dg).
have cls := aer_inward_affine_frame_class cg.
have [D0 dd] := (@norm_class_firstP R T ZV NT oz GT gz A0 G0).1 cls.
have eqn y (ay : A0 y) : D0 y = hom_comp (DG (T0 y)) P.
  have dy := @aer_inward_preimage_differential R T ZV NT oz GT gz a P Q change A G y
    (DG (T0 y)) (norm_class_one_differential dg ay).
  exact (norm_differential_unique GT gz (norm_class_one_differential dd ay) dy).
have cn : 0 <= kc by case: curved.
have estimate (u : T) (v : Z0) (c : R) (nn : 0 <= c) :
    c*NT (P u)*NZ v <= (6/5)*c*NT u*NZ v.
  apply: (ler_wpM2r (inner_norm_nonnegative hZ v)).
  apply: (le_trans (ler_wpM2l nn (aer_inward_stretch change u))).
  by rewrite mulrA [c*_]mulrC.
exists D0; split=> //.
- move=> y ay; exact (@image _ ay).
- move=> y ay; exact (@iso _ ay).
- move=> y ay u v; rewrite (eqn y ay) hom_compE.
  exact (le_trans (@bound _ ay _ _) (estimate _ _ _ cn)).
move=> y ay u v; rewrite (eqn y ay) hom_compE.
apply: (le_trans (@connection _ ay _ _)).
by rewrite -[(6/5)*kc^+2*_]mulrA; exact (estimate _ _ _
  (mulr_ge0 (sqr_ge0 kc) (inner_norm_nonnegative hA (T0 y)))).
Qed.
End InwardAffineFrame.

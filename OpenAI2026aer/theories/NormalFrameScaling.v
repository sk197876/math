(** OpenAI (2026), Lemma 2.10. Scaling the original normal frame. *)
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
  HeightFrame HeightGauge NormalFrame NormalFrameDual NormalCoordinateFrame BaseDilation.
From MK2 Require Import HeightNearestIdentity HeightCurvatureSecondForm HeightProjectorPairings.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalFrameScaling.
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
Variables (S : set X) (A K : set Y) (psi : T -> V) (a : T) (l k : R).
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
Local Notation T0 := (aer_base_dilation a l).
Local Notation A0 := (T0 @^-1` A).
Local Notation psi0 := (fun y : T => psi (T0 y)).
Local Notation G0 := (fun y : T => G (T0 y)).
Hypotheses (lp : 0 < l) (ka : K `<=` A0)
  (size : forall y, K y -> NT (T0 y) <= 4 * l)
  (dg : is_norm_class_one_field NT oz A G DG)
  (image : forall y, A y -> range (G y) = Nor (psi y))
  (iso : forall y, A y -> forall v w, B (G y v) (G y w) = BZ v w)
  (bound : forall y, A y -> forall u v, N (DG y u v) <= kc*NT u*NZ v)
  (connection : forall y, A y -> forall u v,
    NZ (adj (G y) (DG y u v)) <= kc^+2*NT y*NT u*NZ v).

(** Source for [aer_normal_frame_scaling]: blueprint st:scaling
    and eq:st:gauge-bound. The differential carries one power
    of the scale. The bound on the original coordinates of
    the working set supplies the second power for the connection. *)
Theorem aer_normal_frame_scaling :
  exists D0 : T -> Hom T ZV,
    aer_coordinate_normal_frame S A0 K psi0 l curved k G0 D0.
Proof.
have cg := (@norm_class_firstP R T ZV NT oz GT gz A G).2 (ex_intro _ DG dg).
have cls := @aer_base_preimage_class R T ZV NT oz GT gz a l A G 1 cg.
have [D0 dd] := (@norm_class_firstP R T ZV NT oz GT gz A0 G0).1 cls.
have eqn y (ky : K y) : D0 y = l *: DG (T0 y).
  have dy := @aer_base_preimage_differential R T ZV NT oz GT gz a l A G y
    (DG (T0 y)) (norm_class_one_differential dg (@ka y ky)).
  exact (norm_differential_unique GT gz (norm_class_one_differential dd (@ka y ky)) dy).
exists D0; constructor; first exact dd.
- move=> y ay; exact (@image _ ay).
- move=> y ay; exact (@iso _ ay).
- move=> y ky u v.
  rewrite (eqn y ky) !(linZ (hom_eval_linear _)) inner_normZ (gtr0_norm lp).
  apply: (le_trans (ler_wpM2l (ltW lp) (@bound _ (@ka y ky) u v))).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
move=> y ky u v.
rewrite (eqn y ky) !(linZ (hom_eval_linear _)) (linZ (hom_linear _))
  inner_normZ (gtr0_norm lp).
have val := @connection _ (@ka y ky) u v.
have le := ler_wpM2r (inner_norm_nonnegative hZ v)
  (ler_wpM2r (inner_norm_nonnegative hA u) (ler_wpM2l (sqr_ge0 kc) (@size _ ky))).
apply: (le_trans (ler_wpM2l (ltW lp) (le_trans val le))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End NormalFrameScaling.

(** OpenAI (2026), Lemma 2.10. The frame on a scaled chart. *)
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

Section NormalCoordinateFrame.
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

(** Source for [aer_coordinate_normal_frame]: blueprint eq:st:frame-class,
    eq:st:gauge, eq:st:chart-bound and eq:st:gauge-bound.
    The variables of the frame G are the scaled chart coordinates.
    The working set in the original coordinates has radius at
    most four times the scale. *)
Record aer_coordinate_normal_frame : Prop := {
  aer_coordinate_normal_class : is_norm_class_one_field NT oz A G DG;
  aer_coordinate_normal_range : forall y, A y -> range (G y) = Nor (psi y);
  aer_coordinate_normal_isometry : forall y, A y -> forall v w,
    B (G y v) (G y w) = BZ v w;
  aer_coordinate_normal_bound : forall y, K y -> forall u v,
    N (DG y u v) <= kc*(l*NT u)*NZ v;
  aer_coordinate_normal_connection : forall y, K y -> forall u v,
    NZ (adj (G y) (DG y u v)) <= 4*kc^+2 * l*(l*NT u)*NZ v
}.

(** Source for [aer_normal_frame_constant]: blueprint eq:st:chart-bound
    and eq:st:gauge-bound. The factor two bounds the inverse
    chart differential after multiplication by the scale. *)
Definition aer_normal_frame_constant := 2 * Num.max k (4*k^+2).

Hypotheses (kn : 0 <= k) (chartframe : aer_coordinate_normal_frame).
Local Notation c := (if curved then aer_normal_frame_constant else 0).

(** Source for [aer_coordinate_normal_estimates]: blueprint eq:lt:normal-error.
    Compare the length of a tangent vector with the scaled length
    of its coordinate representative. *)
Lemma aer_coordinate_normal_estimates (x : V) :
  patch x -> forall a, Tan x a -> forall v,
  N (D1 x a v) <= c*N a*NZ v /\
  NZ (adj (composite x) (D1 x a v)) <= c * l*N a*NZ v.
Proof.
move=> [y ky <-] a ta v.
have [inv0 fix0 image] := @aer_chart_tangent R m n S W A phi psi chart C M
  (aer_gaussian_inverse geo) (aer_gaussian_map geo) _ (ka ky).
have le := aer_gaussian_lower geo ky (C (psi y) a).
rewrite (fix0 _ ta) in le.
have cn : 0 <= kc by case: curved.
have big : 2*kc <= c.
  rewrite /aer_normal_frame_constant; case: curved; last by rewrite mulr0.
  by apply: (ler_wpM2l (ler0n R 2)); rewrite le_max lexx.
have extra : 2*(4*kc^+2) <= c.
  rewrite /aer_normal_frame_constant; case: curved; last by rewrite expr0n !mulr0.
  by apply: (ler_wpM2l (ler0n R 2)); rewrite le_max lexx orbT.
rewrite hom_compE (norm_coordinate_cancel chart (ka ky)).
split.
- apply: (le_trans (aer_coordinate_normal_bound chartframe ky _ _)).
  apply: (ler_wpM2r (inner_norm_nonnegative hZ v)).
  apply: (le_trans (ler_wpM2l cn le)).
  rewrite mulrCA mulrA.
  exact (ler_wpM2r (inner_norm_nonnegative hB a) big).
apply: (le_trans (aer_coordinate_normal_connection chartframe ky _ _)).
apply: (ler_wpM2r (inner_norm_nonnegative hZ v)).
have lp := ltW (aer_gaussian_scale geo).
apply: (le_trans (ler_wpM2l (mulr_ge0 (mulr_ge0 (ler0n R 4) (sqr_ge0 kc)) lp) le)).
apply: (le_trans _ (ler_wpM2r (inner_norm_nonnegative hB a) (ler_wpM2r lp extra))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_coordinate_normal_differential]: blueprint eq:st:frame-class.
    Composing the given frame with the inverse chart defines the
    ambient field on the coordinate neighbourhood. *)
Lemma aer_coordinate_normal_differential :
  is_norm_class_one_field N oz W composite D1.
Proof.
have dg := aer_coordinate_normal_class chartframe.
have cg := (@norm_class_firstP R T ZV NT oz GT gz A G).2 (ex_intro _ DG dg).
have cf := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have into x (wx : W x) := norm_coordinate_forward_range chart wx.
have cls := @norm_class_compose_on R V T ZV N NT oz GN GT gz W A phi G 1
  into cf cg.
have [L dl] := (@norm_class_firstP R V ZV N oz GN gz W composite).1 cls.
have eqn x (wx : W x) : L x = D1 x.
  have comp := @norm_differential_compose_on R V T ZV N NT oz GN GT gz W A phi G
    x (C x) (DG (phi x)) into (aer_gaussian_inverse geo wx)
    (norm_class_one_differential dg (norm_coordinate_forward_range chart wx)).
  exact (norm_differential_unique GN gz (norm_class_one_differential dl wx) comp).
constructor; first exact (norm_class_one_zero dl).
- move=> x wx; rewrite -(eqn x wx); exact (norm_class_one_differential dl wx).
move=> x wx e ep; have [r [rp bound]] := norm_class_one_continuity dl wx ep.
exists r; split=> // z wz small u.
rewrite -(eqn x wx) -(eqn _ wz).
exact (bound z wz small u).
Qed.
End NormalCoordinateFrame.

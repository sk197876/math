(** OpenAI (2026), proof of Proposition 4.3.
    A coordinate frame on the inherited chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormMetricScaleContinuity RealMetricBackground
  ContinuousMultilinearOne NormHigherDifferentialFirst NormOperatorNormUP
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  NormRegularityOperations ContinuousOperatorUP ScalarNormalizationRegularity
  NormRegularityLocal FiniteNormMetricCompactness HomSpaceNormTopology InnerNormInequalities.
From Federer Require Import InnerConvex InnerNormDifferential
  NormConvexHullDiameter NormDifferentialSubtraction NormDifferentialConvexBound.
From Federer Require Import EuclideanRectangularAdjoint CoareaAdjointBound
  AdjointLaws NormalConeUP NormCoordinateSystemUP NormClassOneActualField
  TangentConeUP.
From OpenAI2026aer Require Import HeightCoordinates SelectionChart ChartCoordinates
  ContactInterior ContactDual NormalFrameDual.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ContactSelection.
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
Local Notation adj := (@euclidean_rectangular_adjoint R j n).
Local Notation trp := (@aer_normal_transpose R j n).
Local Notation Nor S y := (inner_normal_cone N B S y).
Variables (S W : set X) (A : set Y) (phi : V -> T) (psi : T -> V)
  (C : V -> Hom V T) (M : T -> Hom T V)
  (G : T -> ZV) (DG : T -> Hom T ZV).
Local Notation Z := (fun x : V => adj (G (phi x))).
Local Notation D1 := (fun x : V => hom_comp (DG (phi x)) (C x)).
Local Notation DZ := (fun x : V => hom_comp trp (D1 x)).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M z))
  (dg : is_norm_class_one_field NT oz A G DG).

(** Source for [aer_contact_selection_field]: blueprint
    eq:st:frame-class. Compose the frame with the forward
    chart and take its adjoint on the coordinate neighbourhood. *)
Lemma aer_contact_selection_field :
    is_norm_class_one_field N ZN W Z DZ.
Proof.
apply: (@aer_normal_dual_field R j n W (fun x => G (phi x)) D1).
have cg := (@norm_class_firstP R T ZV NT oz GT gz A G).2 (ex_intro _ DG dg).
have cf := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have into x (wx : W x) := norm_coordinate_forward_range chart wx.
have cls := @norm_class_compose_on R V T ZV N NT oz GN GT gz W A phi G 1
  into cf cg.
apply: (@norm_class_one_actual_field R V ZV N oz GN gz W (fun x => G (phi x)) D1
  ((@norm_class_firstP R V ZV N oz GN gz W _).1 cls)).
move=> x wx.
exact (@norm_differential_compose_on R V T ZV N NT oz GN GT gz W A phi G
  x (C x) (DG (phi x)) into (@dc _ wx) (norm_class_one_differential dg (into _ wx))).
Qed.

(** Source for [aer_contact_selection_normal]: blueprint
    eq:st:gauge. The normal range is orthogonal to the
    tangent space. *)
Lemma aer_contact_selection_normal (x : V) (F : ZV) :
    range F = Nor S x -> forall a, norm_tangent_cone N S x a -> adj F a = 0.
Proof.
move=> eqn a ta; apply: (inner_vectors_ext hZ)=> v.
rewrite euclidean_rectangular_adjoint_pairing (bil0r (inner_bilinear hZ)).
have le u : B (F u) a <= 0.
  have nor : Nor S x (F u) by rewrite -eqn; exists u.
  exact (nor a ta).
have hi := le v; have lo := le (0-v).
rewrite (linB (hom_linear _)) (lin0 (hom_linear _))
  (bilBl (inner_bilinear hB)) (bil0l (inner_bilinear hB)) in lo.
by apply/eqP; rewrite eq_le; apply/andP; split=> //; lra.
Qed.

Variables (k C2 : R) (curved : bool).
Local Notation c := (if curved then C2 else 0).
Hypotheses (kn : 0 <= k) (big : 2*k <= c)
  (image : psi @` A = S)
  (metric : aer_contact_interior_metric A psi k)
  (narrow : forall z, A z -> k*NT z <= 1/6)
  (normal : forall z, A z -> range (G z) = Nor S (psi z))
  (iso : forall y, A y -> forall v w, B (G y v) (G y w) = BZ v w)
  (der : forall y, A y -> forall u v, N (DG y u v) <= k*NT u*NZ v).

(** Source for [aer_contact_selection_frame]: blueprint
    eq:st:gauge and eq:st:chart-bound. Only the differential
    in tangent directions enters the frame estimate.
    The flat case allows k equal to zero. *)
Theorem aer_contact_selection_frame :
    aer_selection_frame S curved W Z DZ C2 S.
Proof.
have sw : S `<=` W.
  by rewrite -image; move=> _ [y ay <-]; exact (norm_coordinate_backward_membership chart ay).2.
split=> //; split; first exact aer_contact_selection_field.
constructor=> x sx; have ax := norm_coordinate_forward_range chart (sw _ sx).
- apply: aer_contact_selection_normal.
  by rewrite (@normal _ ax) (norm_coordinate_base_inverse chart sx (sw _ sx)).
- exact (aer_contact_dual_contraction (@iso _ ax)).
move=> a ta w; rewrite hom_compE aer_normal_transposeE /D1 hom_compE.
have [_ left _] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm (phi x) ax.
rewrite (norm_coordinate_base_inverse chart sx (sw _ sx)) in left.
have [P [dp est]] := @metric _ ax.
have le := le_trans (est (C x a))
  (ler_wpM2r (inner_norm_nonnegative hA _) (@narrow _ ax)).
rewrite (norm_differential_unique GT GN dp (@dm _ ax)) (left _ ta) ler_norml in le.
move/andP: le=> [lo hi].
have nn := inner_norm_nonnegative hA (C x a).
have bd : NT (C x a) <= 2*N a by lra.
have step := ler_wpM2l kn bd.
rewrite mulrA [k*2]mulrC in step.
have bound := le_trans step (ler_wpM2r (inner_norm_nonnegative hB _) big).
apply: (le_trans (@euclidean_rectangular_adjoint_bound R j n (DG (phi x) (C x a))
  _ (mulr_ge0 kn nn) (@der _ ax (C x a)) w)).
exact (ler_wpM2r (inner_norm_nonnegative hB _) bound).
Qed.
End ContactSelection.

(** OpenAI (2026), Lemma 8.1. The derivative of the normal frame. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormRegularity
  NormDifferentialUP NormClassOneUP NormDifferentialDirectional
  NormOperatorNormUP NormRegularityDerivativeField NormClassOneLocalLipschitz
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearOne
  ContinuousMultilinearSealed.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness FiniteCoordinates EuclideanHomOperator EuclideanAdjoint
  AdjointLaws AlgebraUP EuclideanEndomorphismAlgebra EuclideanEndomorphismExponential.
From Federer Require Import NormDifferentialBilinearProduct NormDifferentialLocal
  NormDifferentialLinear NormBilinearDifferentialAlgebra NormBoundedBilinearUP
  EuclideanRectangularAdjoint CoareaAdjointBound InnerCauchy InnerNormInequalities
  InnerProductUP InnerProductLaws ContinuousOperatorUP.
From OpenAI2026aer Require Import OperatorCalculus InwardGaugeLipschitz
  InwardGaugeExponential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGaugeSkew.
Variables (R : realType) (m n j : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation Z := (R_n R j).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation B := (@euclidean_inner_product R n).
Local Notation BZ := (@euclidean_inner_product R j).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation NZ := (inner_norm hZ).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GZ := (inner_norm_real_norm hZ).
Local Notation H := (Hom Z Z).
Local Notation ZV := (Hom Z V).
Local Notation O := (@euclidean_operator_norm R j j).
Local Notation G := (@euclidean_operator_norm_is_norm R j j).
Local Notation oz := (@euclidean_operator_norm R j n).
Local Notation gz := (@euclidean_operator_norm_is_norm R j n).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R j n)).
Local Notation opp := (continuous_operator_norm_laws (@euclidean_hom_operator_space R j j)).
Local Notation adj := (@euclidean_rectangular_adjoint R j n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation Id := (hom_of_linear (linear_id Z)).
Variables (A : set T) (F : T -> ZV) (z : T) (D : Hom T ZV).
Hypothesis orth : forall x, A x -> forall v w, B (F x v) (F x w) = BZ v w.

(** Source for [aer_inward_frame_length]: blueprint eq:st:gauge. *)
Lemma aer_inward_frame_length x : A x -> forall v, N (F x v) = NZ v.
Proof.
move=> ax v; apply: inner_norm_value; first exact: inner_norm_nonnegative.
by rewrite inner_norm_sqr (orth ax).
Qed.

(** Source for [aer_inward_frame_transpose]: blueprint eq:st:gauge.
    The adjoint of the frame is a contraction. *)
Lemma aer_inward_frame_transpose x : A x -> forall w, NZ (adj (F x) w) <= N w.
Proof.
move=> ax w.
have high v : N (F x v) <= 1 * NZ v by rewrite mul1r (aer_inward_frame_length ax).
by have := @euclidean_rectangular_adjoint_bound R j n (F x) 1 ler01 high w;
  rewrite mul1r.
Qed.

Hypothesis diff : has_norm_differential NT oz A F z D.

(** Source for [aer_inward_frame_skew]: blueprint st:centre.
    Differentiate the identity for the scalar product of two
    normal vectors in the moving frame. *)
Lemma aer_inward_frame_skew u v w :
  B (D u v) (F z w) = - B (F z v) (D u w).
Proof.
have [L [dl el]] := @aer_fixed_differential R Z V NZ N GZ GN oz gz op
  T NT GT A F z D v diff.
have [M [dm em]] := @aer_fixed_differential R Z V NZ N GZ GN oz gz op
  T NT GT A F z D w diff.
have bound x y : `|B x y| <= 1*(N x*N y) by rewrite mul1r; exact: inner_cauchy.
have rule := @norm_differential_bilinear_product R T V V R^o NT N N abs GT GN GN GA
  B (inner_bilinear hB) 1 A (fun x => F x v) (fun x => F x w) z L M
  ler01 bound dl dm.
have zero := @norm_differential_constant R T R^o NT abs GT GA A z (BZ v w)
  (norm_differential_interior diff).
have same := @norm_differential_domain_agreement R T R^o NT abs GT A
  (fun _ => BZ v w) (fun x => B (F x v) (F x w)) z 0
  (fun x ax => esym (@orth x ax v w)) zero.
have eqn := congr1 (fun P : Hom T R^o => P u) (norm_differential_unique GT GA rule same).
change (B (L u) (F z w)+B (F z v) (M u) = 0) in eqn.
rewrite el em in eqn.
by move: (congr1 (fun a : R => a-B (F z v) (D u w)) eqn); rewrite addrK sub0r.
Qed.

(** Source for [aer_inward_negative_connection]: blueprint st:centre,
    eq:st:gauge-bound. The infinitesimal rotation is the negative
    of the normal connection at the new centre. *)
Theorem aer_inward_negative_connection :
  A z -> exists M : Hom T H, [ /\ (forall u v, M u v = -adj (F z) (D u v)),
    (forall u, aer_inward_skew (M u)) & forall u, O (M u) <= oz (D u) ].
Proof.
move=> az.
pose t := fun u => -hom_comp (adj (F z)) (D u).
have linear_t : linear t.
  by move=> c u v; rewrite /t (hom_linear D) (hom_postcompose_linear _) opprD scalerN.
pose M := @HomMap R T H t (introT (asboolP _) linear_t).
have eqn u v : M u v = -adj (F z) (D u v).
  change ((-hom_comp (adj (F z)) (D u)) v = -adj (F z) (D u v)).
  by rewrite -[(-hom_comp _ _)]scaleN1r hom_scaleE scaleN1r hom_compE.
exists M; split=> //.
- have pair u v w : BZ v (M u w) = -B (F z v) (D u w).
    by rewrite eqn -[(-adj _ _)]scaleN1r (bilZr (inner_bilinear hZ)) scaleN1r
      euclidean_rectangular_adjoint_pairing.
  move=> u v w.
  by rewrite (inner_symmetric hZ) !pair opprK (inner_symmetric hB) aer_inward_frame_skew opprK.
move=> u; apply: (norm_operator_least (opp _) (norm_operator_nonnegative (op _)))=> v.
rewrite eqn inner_normN.
exact: (le_trans (aer_inward_frame_transpose az _) (norm_operator_bound (op _) v)).
Qed.
End InwardGaugeSkew.

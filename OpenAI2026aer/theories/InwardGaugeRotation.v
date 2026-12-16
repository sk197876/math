(** OpenAI (2026), Lemma 8.1. Rotating a normal frame. *)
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
From Federer Require Import NormDifferentialChain NormRegularityOperations
  NormRegularityBilinear NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws
  TraceCyclic.
From OpenAI2026aer Require Import OperatorCalculus InwardGaugeLipschitz
  InwardGaugeExponential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGaugeRotation.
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
Variables (A : set T) (F : T -> ZV) (D : T -> Hom T ZV)
  (E : H -> H) (DE : H -> Hom H H) (M : Hom T H) (U a L : R).
Hypotheses (exponential : aer_inward_exponential E DE U a)
  (skew : forall u, aer_inward_skew (M u)).
Local Notation rot x := (E (M x)).
Local Notation drot x := (hom_comp (DE (M x)) M).
Local Notation Y := (fun x => hom_comp (F x) (E (M x))).


(** Source for [aer_inward_rotated_range]: blueprint st:centre.
    The rotation is onto, so the frame spans the same space. *)
Lemma aer_inward_rotated_range x : range (Y x) = range (F x).
Proof.
have [_ onto] := exponential.2.2.1 _ (skew x).
apply/seteqP; split.
- by move=> _ [v _ <-]; exists (rot x v).
move=> _ [w _ <-]; have [v eqn] := onto w.
by exists v=> //; rewrite hom_compE eqn.
Qed.

(** Source for [aer_inward_rotated_pairing]: blueprint eq:st:gauge. *)
Lemma aer_inward_rotated_pairing x :
  (forall v w, B (F x v) (F x w) = BZ v w) ->
  forall v w, B (Y x v) (Y x w) = BZ v w.
Proof.
move=> iso v w; rewrite !hom_compE iso.
exact ((exponential.2.2.1 _ (skew x)).1 v w).
Qed.

(** Source for [aer_inward_composed_bound]: blueprint eq:st:gauge.
    Composition is bounded for the operator norms. *)
Lemma aer_inward_composed_bound (P : ZV) (Q : H) :
  oz (hom_comp P Q) <= 1 * (oz P * O Q).
Proof.
rewrite mul1r.
have np := norm_operator_nonnegative (op P).
apply: (norm_operator_least (op _) (mulr_ge0 np (norm_operator_nonnegative (opp Q))))=> v.
rewrite hom_compE -mulrA.
exact (le_trans (norm_operator_bound (op P) _) (ler_wpM2l np (norm_operator_bound (opp Q) v))).
Qed.

Hypotheses (lop : 1 <= L) (bound : forall u, O (M u) <= L * NT u)
  (diff : forall x, A x -> has_norm_differential NT oz A F x (D x)).

(** Source for [aer_inward_rotated_class]: blueprint eq:st:frame-class.
    Composition with the smooth exponential preserves the
    differentiability of the original frame. *)
Theorem aer_inward_rotated_class i :
  (1 <= i)%N -> norm_class GT gz A F i ->
  norm_class GT gz A (fun x => Y x) i /\
  exists DY : T -> Hom T ZV, is_norm_class_one_field NT oz A (fun x => Y x) DY /\
    forall x, A x -> forall u v,
      DY x u v = D x u (rot x v) + F x (drot x u v).
Proof.
move=> ip cf.
have int x (ax : A x) := norm_differential_interior (@diff x ax).
have high : norm_bounded_linear NT O M by exists L; split=> //; exact (le_trans ler01 lop).
have cr := @norm_class_compose_on R T H H NT O O GT G G A setT M E i
  (fun _ _ => I) (norm_class_linear GT G i int high) (exponential.1 i).
have cb : norm_bounded_bilinear oz O oz (@hom_comp R Z Z V).
  split; first exact (@hom_comp_bilinear R Z Z V).
  exists 1; split; first exact ler01.
  exact aer_inward_composed_bound.
have cy := @norm_class_bilinear R T ZV H ZV NT oz O oz GT gz G gz A F
  (fun x => rot x) (@hom_comp R Z Z V) i cb cf cr.
split=> //.
have [DY dy] := (@norm_class_firstP R T ZV NT oz GT gz A _).1 (norm_class_lower ip cy).
exists DY; split=> // x ax u v.
have dm := norm_differential_linear GT G (int x ax) high.
have de := norm_differential_chain GT G G dm (exponential.2.1 (M x)).
have dr := norm_differential_restrict (fun _ hx => conj hx I) (int x ax) de.
have rule := @norm_differential_bilinear_product R T ZV H ZV NT oz O oz GT gz G gz
  (@hom_comp R Z Z V) (@hom_comp_bilinear R Z Z V) 1 A F
  (fun x => rot x) x (D x) (drot x) ler01 aer_inward_composed_bound (@diff x ax) dr.
by rewrite (norm_differential_unique GT gz (norm_class_one_differential dy ax) rule).
Qed.
End InwardGaugeRotation.

(** MK2, Definition 3.4. Differentiation of a curve on a
    subset of the real line. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import TensorUP Bilinear Hom ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP TangentConeUP NormVanishingTangent PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DerivativeOnSubsets.
Variables (R : realType) (Y : lmodType R) (NY : Y -> R).
Hypothesis hNY : is_real_norm NY.
Local Notation X := R^o.
Local Notation N := (fun t : X=>`|t|).
Local Notation hN := (scalar_absolute_value_norm R).
Local Notation RX := (real_norm_metric_space hN).

(** Source for [mk2_scalar_tangent_spans]: MK2 3.4, the condition
    that the linear span of Tan(S,a) equals the real line. Every
    subspace containing the cone must contain the entire line. *)
Definition mk2_scalar_tangent_spans (S : set X) (a : X) : Prop :=
  forall T : subspace X,
    (forall t,norm_tangent_cone N S a t -> T t) -> forall t,T t.

(** Source for [mk2_derivative_on_subset_graph]: MK2 3.4, the
    exact domain and value of gamma'. An ordinary differential on
    an open neighbourhood represents the scalar derivative by
    evaluation on the unit vector 1. *)
Definition mk2_derivative_on_subset_graph (S : set X) (g : X -> Y)
    (a : X) (v : Y) : Prop :=
  @closure RX S a /\ mk2_scalar_tangent_spans S a /\
  exists (U : set X) (b : X -> Y) (D : Hom X Y),
    @open RX U /\ has_norm_differential N NY U b a D /\
    (forall x,S x -> U x -> b x=g x) /\ D 1=v.

(** Source for [mk2_derivative_on_subset_unique]: MK2 3.4–3.5,
    independence from the local extension. Federer 3.1.22 says
    the two differentials agree on the tangent cone. Since their
    equality set is a subspace, they agree on the full real line. *)
Lemma mk2_derivative_on_subset_unique (S : set X) (g : X -> Y) :
  forall a v w, mk2_derivative_on_subset_graph S g a v ->
    mk2_derivative_on_subset_graph S g a w -> v=w.
Proof.
move=> a v w [hCl [hSpan [U [b [D [_ [hD [hb <-]]]]]]]]
  [_ [_ [V [c [E [_ [hE [hc <-]]]]]]]].
have hEq0 : D 0=E 0 by rewrite !lin0 //; exact: hom_linear.
have hEqAdd x y : D x=E x -> D y=E y -> D (x+y)=E (x+y).
  by move=> hx hy; rewrite !(linD (hom_linear D)) !(linD (hom_linear E)) hx hy.
have hEqZ c0 x : D x=E x -> D (c0*:x)=E (c0*:x).
  by move=> hx; rewrite !(linZ (hom_linear D)) !(linZ (hom_linear E)) hx.
pose T := @Subspace R X [set t | D t=E t] hEq0 hEqAdd hEqZ.
apply: (hSpan T _ (1:X))=> t ht.
apply: (@norm_differentials_agree_on_tangent R X Y N NY hN hNY U V S b c a D E
  hD hE hCl _ t ht).
by move=> x hxS hxU hxV; rewrite (hb x hxS hxU) (hc x hxS hxV).
Qed.

(** Source for [mk2_derivative_on_subset]: MK2 3.4,
    the partial function gamma' on the real line. *)
Definition mk2_derivative_on_subset (S : set X) (g : X -> Y) : partial_function X Y :=
  @Build_partial_function X Y (mk2_derivative_on_subset_graph S g)
    (@mk2_derivative_on_subset_unique S g).

(** Source for [mk2_derivative_on_subsetP]: MK2 3.4,
    the domain and value clauses of the derivative on a subset. *)
Lemma mk2_derivative_on_subsetP (S : set X) (g : X -> Y) a v :
  partial_function_graph (mk2_derivative_on_subset S g) a v <->
    mk2_derivative_on_subset_graph S g a v.
Proof. by []. Qed.
End DerivativeOnSubsets.

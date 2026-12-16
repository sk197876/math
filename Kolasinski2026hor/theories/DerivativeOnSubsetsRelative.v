(** MK2, Remark 3.5. The derivative on subsets of the real line
    is Federer's relative differential written as a vector. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import TensorUP Bilinear Hom ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocal NormBoundedLinearTopology TangentConeUP
  PartialFunctionUP RelativeDifferentialUP RelativeDifferentialRestriction.
From MK2 Require Import DerivativeOnSubsets.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DerivativeOnSubsetsRelative.
Variables (R : realType) (Y : lmodType R) (NY : Y -> R).
Hypothesis hNY : is_real_norm NY.
Local Notation X := R^o.
Local Notation N := (fun t : X=>`|t|).
Local Notation hN := (scalar_absolute_value_norm R).
Local Notation RX := (real_norm_metric_space hN).

(** Source for [mk2_scalar_differential_apply]: MK2 3.4–3.5,
    the vector gamma'(a) represents the linear differential on
    the one-dimensional source. Supporting scalar evaluation. *)
Lemma mk2_scalar_differential_apply (D : Hom X Y) t : D t = t *: D 1.
Proof.
have e : t *: (1:X) = t := mulr1 t.
by rewrite -{1}e (linZ (hom_linear D)).
Qed.

(** Source for [mk2_derivative_on_subset_relative]: MK2 3.5, the
    generalisation of the scalar derivative as in Federer 3.1.22.
    The relative differential is the restriction to the tangent
    cone of multiplication by the derivative vector in 3.4. The
    span condition recovers that vector uniquely. *)
Theorem mk2_derivative_on_subset_relative (S : set X) (g : X -> Y) a v :
  partial_function_graph (@mk2_derivative_on_subset R Y NY hNY S g) a v <->
    @mk2_scalar_tangent_spans R S a /\
    exists D : partial_function X Y,
      @has_relative_norm_differential R X Y N NY hN S S g a D /\
      forall t, norm_tangent_cone N S a t -> partial_function_graph D t (t*:v).
Proof.
rewrite mk2_derivative_on_subsetP; split.
- move=> [hCl [hSpan [U [b [D [hOpen [hD [hb hOne]]]]]]]].
  split=> //.
  have [L hL] := @tangent_differential_restriction_exists R X Y N S a D.
  exists L; split.
  + split=> //; exists U,b,D; split=> //; split; last exact hL.
    move=> x hx hU; split=> //; exact: esym (hb x hx hU).
  move=> t ht; apply/(hL _ _); split=> //.
  by rewrite mk2_scalar_differential_apply hOne.
move=> [hSpan [L [[hCl [U [b [D [hD [hAgree hL]]]]]] hValue]]].
have hEq0 : D 0=(0:X)*:v by rewrite (lin0 (hom_linear D)) scale0r.
have hEqAdd x y : D x=x*:v -> D y=y*:v -> D (x+y)=(x+y)*:v.
  by move=> hx hy; rewrite (linD (hom_linear D)) hx hy scalerDl.
have hEqZ c x : D x=x*:v -> D (c*:x)=(c*:x)*:v.
  by move=> hx; rewrite (linZ (hom_linear D)) hx scalerA.
pose T := @Subspace R X [set t | D t=t*:v] hEq0 hEqAdd hEqZ.
have hTan t : norm_tangent_cone N S a t -> T t.
  move=> ht; exact ((hL t (t*:v)).1 (hValue t ht)).2.
have hOne := hSpan T hTan (1:X).
change (D 1 = 1*:v) in hOne; rewrite scale1r in hOne.
pose V : set RX := @interior RX U.
have hVU : V `<=` U.
  move=> x hx; exact: interior_subset hx.
have hVopen : @open RX V := @open_interior RX U.
have hVa : V a.
  exact ((@norm_domain_interior_neighbourhood R X N hN U a).1 (norm_differential_interior hD)).
have hInt : norm_domain_interior N V a.
  apply/(@norm_domain_interior_neighbourhood R X N hN V a).
  exact: open_nbhs_nbhs (conj hVopen hVa).
have hDV := @norm_differential_restrict R X Y N NY U V b a D hVU hInt hD.
split=> //; split=> //; exists V,b,D; split=> //; split=> //; split=> //.
move=> x hxS hxV; exact: esym (hAgree x hxS (hVU x hxV)).2.
Qed.
End DerivativeOnSubsetsRelative.

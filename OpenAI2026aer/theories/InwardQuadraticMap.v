(** OpenAI (2026), Proposition 7.4. A quadratic term in the equation for the velocity *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric CompleteMetricUP
  NormDifferentialUP NormClassOneUP NormRegularity NormRegularityOperations
  NormClassOneRestriction NormOpenDomainLaws NormDifferentialLocal NormDifferentialDirectional
  NormDiffeomorphismUP NormLocalDiffeomorphism NormDifferentialInverseIdentities
  NormDifferentialLinear NormDifferentialArithmetic NormRegularityBilinear
  ProductInnerDifferential NormDifferentialBilinearProduct NormBoundedBilinearUP
  NormBilinearDifferentialAlgebra.
From OpenAI2026aer Require Import InwardBanachInverse.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardQuadraticMap.
Variables (R : realType) (P L W : lmodType R) (N : P -> R) (NL : L -> R)
  (NW : W -> R) (gx : is_real_norm N) (gl : is_real_norm NL) (gw : is_real_norm NW).
Variables (A : set P) (j : nat) (G : P -> L) (B : L -> P -> W) (D : W -> P -> P)
  (H : Hom P P).
Hypotheses (jp : (0 < j)%N) (zero : A 0) (cg : norm_class gx gl A G j)
  (bb : norm_bounded_bilinear NL N NW B) (bd : norm_bounded_bilinear NW N N D)
  (bh : norm_bounded_linear N N H).
Local Notation Id := (hom_of_linear (linear_id P)).
Local Notation ball r := [set x | N x < r].
Local Notation F := (fun u => B (G u) u).
Local Notation K := (fun u => D (F u) u).
Local Notation Q := (fun u => u + H (K u)).


(** Source for [aer_inward_quadratic_map]: blueprint ce:weights.
    Both factors in the last bilinear product vanish at zero.
    Thus the derivative of the integral term vanishes there. *)
Theorem aer_inward_quadratic_map :
  [ /\ norm_class gx gx A Q j, Q 0 = 0 &
    has_norm_differential N N A Q 0 Id ].
Proof.
have oa x (ax : A x) : norm_domain_interior N A x :=
  (@norm_class_continuous R P L N NL gx gl A G j cg x ax).1.
have bi : norm_bounded_linear N N Id.
  exists 1; split; first exact: ler01.
  by move=> u; rewrite mul1r hom_of_linearE.
have ci := @norm_class_linear R P P N N gx gx A Id j oa bi.
have cf := @norm_class_bilinear R P L P W N NL N NW gx gl gx gw A G id B j bb cg ci.
have ck := @norm_class_bilinear R P W P P N NW N N gx gw gx gx A F id D j bd cf ci.
have inside x (_ : @setT P x) : norm_domain_interior N setT x by exists 1; split=> //.
have ch := @norm_class_linear R P P N N gx gx setT H j
  inside bh.
split.
- exact (norm_class_add ci (@norm_class_compose_on R P P P N N N gx gx gx A setT
    K H j (fun _ _ => I) ck ch)).
- by rewrite (lin0 (bd.1.2 _)) (lin0 (hom_linear H)) addr0.
have [T field] := (@norm_class_firstP R P W N NW gx gw A F).1 (norm_class_lower jp cf).
have di := @norm_differential_linear R P P N N gx gx A 0 Id (oa _ zero) bi.
have [c [cp cap]] := bd.2.
have dk := @norm_differential_bilinear_product R P W P P N NW N N gx gw gx gx
  D bd.1 c A F id 0 (T 0) Id cp cap (norm_class_one_differential field zero) di.
have dh := @norm_differential_linear R P P N N gx gx setT (K 0) H
  (inside _ I) bh.
have add := norm_differential_add gx di
  (@norm_differential_compose_on R P P P N N N gx gx gx A setT K H 0 _ _
    (fun _ _ => I) dk dh).
have same : Id + hom_comp H (norm_bilinear_product_linear_term bd.1 (F 0) 0 (T 0) Id) = Id.
  apply: hom_ext=> v.
  change (v + H (D (T 0 v) 0 + D (B (G 0) 0) v) = v).
  by rewrite (lin0 (bd.1.2 _)) (lin0 (bb.1.2 _)) (lin0 (bd.1.1 _))
    addr0 (lin0 (hom_linear H)) addr0.
by rewrite same in add.
Qed.

(** Source for [aer_inward_quadratic_inverse]: blueprint ce:weights.
    In a complete space the equation has a unique small solution
    for each right hand side sufficiently close to zero. *)
Theorem aer_inward_quadratic_inverse :
  is_complete_metric_space (real_norm_metric_space gx) ->
  exists (r : R) g, [ /\ 0 < r, ball r `<=` A, g 0 = 0,
    is_norm_diffeomorphism gx gx (ball r) (Q @` ball r) Q g j &
    has_norm_differential N N (Q @` ball r) g 0 Id ].
Proof.
move=> full.
have [cq q0 dq] := aer_inward_quadratic_map.
exact (@aer_inward_banach_inverse R P N gx full A Q j jp cq zero q0 dq).
Qed.
End InwardQuadraticMap.

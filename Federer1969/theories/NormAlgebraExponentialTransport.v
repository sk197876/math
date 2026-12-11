(** Federer (1969), 5.4.11, p. 633. The exponential commutes with
    adjoints and preserves a commuting projection. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import Hom AlgebraUP AlgebraPowers Bilinear DividedBinomial
  RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology.
From Federer Require Import NormAlgebraExponentialSeries.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ExponentialTransport.
Variables (R : realType) (A : algebra R) (N : A -> R) (hN : is_real_norm N).
Local Notation mul := (alg_mul A).
Local Notation u := (alg_one A).
Local Notation P := (@algebra_power R A).
Local Notation S := (@norm_algebra_exponential_partial R A).
Local Notation T := (real_norm_metric_space hN).
Variable E : A -> A.
Hypothesis hE : forall x, (fun n => (S x n : T)) @ \oo --> (E x : T).

(** Source for [norm_algebra_exponential_linear_limit]:
    5.4.11, p. 633. The adjoint identity in the opening paragraph. This
    supporting limit law transfers the exponential prefixes through a
    continuous linear map. *)
Lemma norm_algebra_exponential_linear_limit (H : Hom A A) x :
  norm_bounded_linear N N H -> (fun n => (H (S x n) : T)) @ \oo --> (H (E x) : T).
Proof.
move=> hH W hW.
exact (@hE x _ (@norm_bounded_linear_continuous R A A N N hN hN H hH (E x) W hW)).
Qed.

(** Source for [norm_algebra_exponential_antimultiplicative]:
    5.4.11, p. 633. The adjoint identity in the opening paragraph. This
    formalisation applies to each bounded linear unital map that reverses
    multiplication. *)
Theorem norm_algebra_exponential_antimultiplicative (H : Hom A A) :
  norm_bounded_linear N N H -> H u = u ->
  (forall y z, H (mul y z) = mul (H z) (H y)) ->
  forall x, H (E x)=E (H x).
Proof.
move=> hH h1 hAnti x.
have hP n : H (P x n) = P (H x) n.
  elim: n=> [|n ih]; first exact h1.
  rewrite /= hAnti ih.
  by rewrite -{2}(algebra_power1 (H x)) -algebra_power_add addn1.
have hS : (fun n => (H (S x n) : T)) = (fun n => (S (H x) n : T)).
  apply: funext=> n.
  rewrite /S -hom_as_linearE linear_sum.
  apply: eq_bigr=> i _.
  by rewrite /divided_power linearZ /= ?hom_as_linearE hP.
have hh := @norm_algebra_exponential_linear_limit H x hH.
rewrite hS in hh.
exact: (@cvg_unique T (@metric_hausdorff R T) _ _ _ _ hh (@hE (H x))).
Qed.

(** Source for [norm_algebra_exponential_commutes]:
    5.4.11, p. 633. The invariant coordinate subspace in the last
    paragraph. This supporting law shows that the exponential commutes
    with any operator that commutes with its argument. *)
Theorem norm_algebra_exponential_commutes (p x : A) :
  (forall y z, N (mul y z) <= N y * N z) ->
  mul p x=mul x p -> mul p (E x)=mul (E x) p.
Proof.
move=> hM hx.
have hP n : mul p (P x n) = mul (P x n) p.
  elim: n=> [|n ih]; first by rewrite algebra_power0 alg_unitr alg_unitl.
  by rewrite /= alg_assoc hx -alg_assoc ih alg_assoc.
pose L := @HomMap R A A (mul p) (introT (asboolP _) ((alg_bilinear A).2 p)).
pose M := @HomMap R A A (fun y => mul y p) (introT (asboolP _) ((alg_bilinear A).1 p)).
have hL : norm_bounded_linear N N L.
  exists (N p); split; first exact (real_seminorm_nonnegative hN.1 p).
  exact: hM p.
have hM' : norm_bounded_linear N N M.
  exists (N p); split; first exact (real_seminorm_nonnegative hN.1 p).
  move=> y; rewrite mulrC; exact (hM y p).
have eS : (fun n => (L (S x n) : T)) = (fun n => (M (S x n) : T)).
  apply: funext=> n.
  rewrite /S -!hom_as_linearE !linear_sum.
  apply: eq_bigr=> i _.
  rewrite /divided_power !linearZ /= ?hom_as_linearE.
  congr (_ *: _); exact (hP i).
have hl := @norm_algebra_exponential_linear_limit L x hL.
have hm := @norm_algebra_exponential_linear_limit M x hM'.
rewrite eS in hl.
exact: (@cvg_unique T (@metric_hausdorff R T) _ _ _ _ hl hm).
Qed.
End ExponentialTransport.

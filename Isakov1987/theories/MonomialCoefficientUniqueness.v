(** Isakov (1987), Lemma 1, p. 284 of the English translation.
    A finite sum of distinct coordinate monomials is
    determined by its coefficient family. Apply univariate
    coefficient uniqueness in one coordinate at a time. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import GrassmannAbbreviations PolynomialCoefficientUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section MonomialCoefficientUniqueness.
Variables (R : realType) (r : nat).
Local Notation A n := {ffun 'I_n -> 'I_r.+1}.
Local Notation E n := (R_n R n).

Theorem isakov_lemma_1_monomial_coefficients_unique n (c : A n -> R) :
  (forall x : E n, \sum_(a : A n) c a * \prod_i x i ^+ (a i) = 0) ->
  forall a, c a = 0.
Proof.
elim: n c=> [|n ih] c zero a.
- have unique b : b = a.
    by apply/ffunP=> i; case: i.
  have value := zero (0:E 0).
  rewrite (bigD1 a) //= in value.
  have remaining : \sum_(b : A 0 | b != a) c b * \prod_i (0:E 0) i ^+ (b i) = 0.
    by apply: big1=> b; rewrite (unique b) eqxx.
  by rewrite remaining addr0 big_ord0 mulr1 in value.
pose join (p : 'I_r.+1 * A n) : A n.+1 :=
  [ffun i => if unlift ord0 i is Some j then p.2 j else p.1].
pose parts (b : A n.+1) : 'I_r.+1 * A n := (b ord0, [ffun i => b (lift ord0 i)]).
have at_head p : join p ord0 = p.1 by rewrite /join ffunE unlift_none.
have at_tail p i : join p (lift ord0 i) = p.2 i by rewrite /join ffunE liftK.
have join_parts : cancel parts join.
  move=> b; apply/ffunP=> i; case: (unliftP ord0 i)=> [j ->|->].
  - by rewrite at_tail /parts ffunE.
  - by rewrite at_head.
have parts_join : cancel join parts.
  case=> a0 tail; rewrite /parts at_head /=; f_equal.
  by apply/ffunP=> i; rewrite ffunE at_tail.
have univariate j (y : E n) :
    \sum_(b : A n) c (join (j,b)) * \prod_i y i ^+ (b i) = 0.
  pose coeff (l : nat) : R^o := \sum_(b : A n) c (join (inord l,b)) * \prod_i y i ^+ (b i).
  have value : coeff (val j) = \sum_(b : A n) c (join (j,b)) * \prod_i y i ^+ (b i).
    by rewrite /coeff inord_val.
  rewrite -value.
  apply: (@finite_power_coefficients_zero R (@pchar_num R) R^o r.+1 coeff _ j (ltn_ord j))=> t.
  pose x : E n.+1 := [ffun i => if unlift ord0 i is Some l then y l else t].
  have x0 : x ord0 = t by rewrite /x ffunE unlift_none.
  have xi i : x (lift ord0 i) = y i by rewrite /x ffunE liftK.
  rewrite -[RHS](zero x) (reindex_onto join parts (fun b _ => join_parts b)).
  rewrite [in RHS](eq_bigl predT); last by move=> p; rewrite parts_join eqxx.
  have pair_sum : (\sum_(l < r.+1) \sum_(b : A n) c (join (l,b))*\prod_i x i ^+ (join (l,b) i)) =
      (\sum_(p : ('I_r.+1 * A n)%type) c (join p)*\prod_i x i ^+ (join p i)).
    by rewrite pair_bigA; apply: eq_bigr=> [[l b] _].
  rewrite -pair_sum.
  change ((\sum_(l < r.+1) t^+l*(coeff l : R)) =
    \sum_(l < r.+1) \sum_(b : A n) c (join (l,b))*\prod_i x i ^+ (join (l,b) i)).
  apply: eq_bigr=> l _; rewrite /coeff inord_val.
  rewrite mulr_sumr; apply: eq_bigr=> b _.
  rewrite big_ord_recl x0 at_head.
  have powers : (\prod_i x (lift ord0 i) ^+ (join (l,b) (lift ord0 i))) = \prod_i y i ^+ (b i).
    by apply: eq_bigr=> i _; rewrite xi at_tail.
  by rewrite powers mulrCA.
rewrite -(join_parts a).
exact: (ih (fun b => c (join ((parts a).1,b))) (univariate (parts a).1) (parts a).2).
Qed.

End MonomialCoefficientUniqueness.

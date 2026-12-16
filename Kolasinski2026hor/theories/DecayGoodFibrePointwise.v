(** Kolasiński, Lemma 9.19, equation (THXg-v).
    The pointwise sum is over the actual active sheet indices.
    Enumerate them with their multiplicities and apply the linear
    Hessian to the average of their differentials. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import Hom Bilinear NumericalSum NumericalSumFiniteSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGoodFibrePointwise.
Variables (R : realType) (H : lmodType R) (J : choiceType) (Q : nat).
Variables (E : set J) (e : 'I_Q -> J) (dg du : H) (df : J -> H).
Variables (Hess : Hom H R^o) (flux : H -> R^o).
Local Notation q := (Q%:R : R).
Local Notation remainder j := (Hess (df j-du)-(flux (df j)-flux du)).
Let combined j := if pselect (E j) then remainder j+flux (df j) else 0.

Theorem mk2_9_19_good_fibre_pointwise_sum :
  (0 < Q)%N -> injective e -> E=e @` setT -> dg=q^-1 *: (\sum_i df (e i)) ->
  numerical_sum setT (fun j => (combined j)%:E) = Some (q*(Hess (dg-du)+flux du))%:E.
Proof.
move=> Q0 injective_e active average.
pose F := [fset e i | i in enum 'I_Q]%fset.
have beyond j : j \notin F -> combined j=0.
  move=> outside; rewrite /combined; case: pselect=> // hj; exfalso.
  move/negP: outside=> absent; apply: absent.
  rewrite active in hj; have [i _ <-] := hj.
  by apply/imfsetP; exists i; rewrite ?mem_enum.
rewrite (@numerical_sum_real_finite_support R J setT F combined (fun _ _ => I) (fun j _ => beyond j)).
have from_enum : (\sum_(j <- F) combined j) = \sum_i combined (e i).
  rewrite /F big_imfset /=; last by move=> i j _ _; exact: injective_e.
  by rewrite undup_id ?enum_uniq // big_enum.
rewrite from_enum.
have on_enum i : combined (e i) = Hess (df (e i)-du)+flux du.
  have on_sheet : E (e i) by rewrite active; exists i.
  rewrite /combined; case: (pselect (E (e i)))=> [inside|outside].
  - by ring.
  by exfalso; exact: outside on_sheet.
rewrite (eq_bigr _ (fun i _ => on_enum i)) big_split sumr_const card_ord.
have signed_sum : (\sum_i Hess (df (e i)-du)) = (\sum_i Hess (df (e i)))-q*Hess du.
  rewrite (eq_bigr (fun i => Hess (df (e i))-Hess du)); last by move=> i _; exact: (linB (hom_linear Hess)).
  by rewrite sumrB sumr_const card_ord -mulr_natr; ring.
have Hess_dg : Hess dg = q^-1*(\sum_i Hess (df (e i))).
  rewrite average (linZ (hom_linear Hess)).
  change (q^-1 * Hess (\sum_i df (e i)) = q^-1 * (\sum_i Hess (df (e i)))).
  congr (_ * _); exact: (linear_sum (hom_as_linear Hess)).
have q_neq : q!=0 by rewrite pnatr_eq0 -lt0n.
have scale : q*Hess dg = \sum_i Hess (df (e i)).
  by rewrite Hess_dg mulrA (mulfV q_neq) mul1r.
have subtract : Hess (dg-du)=Hess dg-Hess du := linB (hom_linear Hess) dg du.
have expanded : q*Hess dg-q*Hess du+q*flux du=q*(Hess dg-Hess du+flux du) by ring.
have flux_sum : (flux du)*+Q=q*flux du.
  change (((flux du : R)*+Q)=q*(flux du : R)).
  exact: esym (@mulr_natl R (flux du : R) Q).
rewrite signed_sum flux_sum subtract -scale.
exact: (congr1 (fun t : R => Some t%:E) expanded).
Qed.

End DecayGoodFibrePointwise.

(** Isakov (1987), proof of Theorem 2, pp. 284–285. The
    Taylor comparisons on the common good set give the
    Hölder bound for the Whitney modulus on each compact subset. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  EuclideanLebesgueDimensions EuclideanBallVolume RealPower ProductSections CoveringFamilyUP MetricClosedBalls
  HilbertFormCompactness RealNormUP
  SymmetricMultiIndices SymmetricDividedMonomials SymmetricForms SymmetricOperatorNormUP SymmetricOperatorNorm PolynomialFunctions
  WhitneyModulusUP ExtendedSupremumUP.
From Isakov1987 Require Import ApproximateJet CompactTaylorRemainder UniformTaylorComparison PolynomialJet
  HolderTaylorComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolderWhitneyCondition.
Variables (R : realType) (n m r : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Local Notation B a u := (@metric_open_ball R X a u).
Local Notation K a u := (@metric_closed_ball R X a u).
Local Notation M := (symmetric_multi_index n).
Local Notation zero := (symmetric_multi_zero n).
Variables (C : set X) (f : M -> E -> Y) (alpha : R).
Local Notation P := (@isakov_1_jet_polynomial R n m r f).
Local Notation T := (@isakov_1_taylor_polynomial R n m r f zero).
Local Notation gauge b := (fun t : R => b*(t^+r*real_power `|t| alpha)).
Local Notation exception b := ((@isakov_taylor_bad_increments_for_gauge R n m r C f (gauge b)) `|`
  (@isakov_1_outside_compact_increments R n C)).
Local Notation modulus := (@whitney_modulus R n Y (N m) r P).

Local Lemma isakov_2_taylor_value_at_centre a : T a a=f zero a.
Proof.
pose z := [ffun _ : 'I_n => (ord0 : 'I_r.+1)].
have value_z : isakov_1_multi_index z=zero.
  by apply/ffunP=> j; rewrite /isakov_1_multi_index /z !ffunE.
have shift_z : isakov_1_shift_index zero zero = zero.
  by apply/ffunP=> j; rewrite /isakov_1_shift_index /zero !ffunE.
rewrite /isakov_1_taylor_polynomial (bigD1 z) ?value_z ?symmetric_multi_degree_zero ?add0n ?leq0n //.
have z_app j : val (z j)=0%N by rewrite /z ffunE.
have factors : \prod_(j < n) (a-a) j ^+ val (z j) = 1.
  by apply: big1=> j _; rewrite z_app expr0.
have factorial : symmetric_multi_factorial zero = 1%N.
  by rewrite /symmetric_multi_factorial; apply: big1=> j _; rewrite /zero ffunE.
rewrite factors factorial shift_z divr1 scale1r.
have remainder : \sum_(b | ((symmetric_multi_degree (isakov_1_multi_index b) <= r)%N) && (b != z))
    (((\prod_(j < n) (a-a) j ^+ val (b j)) / (symmetric_multi_factorial (isakov_1_multi_index b))%:R) *:
      f (isakov_1_shift_index zero (isakov_1_multi_index b)) a) = 0.
  apply: big1=> b /andP[_ nz].
  have [j diff] : exists j, b j != ord0.
    apply: contrapT=> none.
    have all j : b j = ord0.
      case: (eqVneq (b j) (ord0 : 'I_r.+1))=> [//|different].
      exfalso; exact: (none (ex_intro _ j different)).
    have same : b=z by apply/ffunP=> j; rewrite /z ffunE; exact: all.
    by rewrite same eqxx in nz.
  have j0 : (0 < val (b j))%N by rewrite lt0n; apply: contra diff=> /eqP h; apply/eqP/val_inj; exact h.
  have zero_power : (0:R)^+(val (b j))=0.
    by case: (val (b j)) j0=> // n' _; rewrite expr0n.
  have product_zero : (\prod_(i < n) (a-a) i ^+ val (b i))=0.
    rewrite (bigD1 j) // subrr ffunE zero_power.
    exact: mul0r.
  by rewrite product_zero mul0r scale0r.
rewrite remainder.
exact: addr0.
Qed.

Local Lemma isakov_2_holder_taylor_off_exception b a z t :
  C a -> a <> z -> B a t z ->
  ~ @isakov_translated_increment_exception R n (exception b) a t z ->
  N m (f zero z-T a z) <= b*((N n (z-a))^+r*real_power (N n (z-a)) alpha).
Proof.
move=> Ca different near not_exception.
have not_bad : ~ (exception b) (a,z-a) by move=> bad; apply: not_exception; split=> //; exact: ltW near.
have Cz : C z.
  apply: contrapT=> outside; apply: not_bad; right.
  by rewrite /isakov_1_outside_compact_increments /preimage /mkset /= addrC subrK.
rewrite leNgt; apply/negP=> error; apply: not_bad; left.
rewrite /isakov_taylor_bad_increments_for_gauge /mkset /= (addrC a (z-a)) subrK.
split=> //; split=> //; split; last by rewrite ger0_norm ?inner_norm_nonnegative.
by move/eqP; rewrite subr_eq0=> /eqP equal; exact: different (esym equal).
Qed.

Theorem isakov_2_uniform_sets_holder_whitney_condition :
  0 < alpha -> exists eta : R, 0 < eta /\
  forall (F : set X) (b delta : R), F `<=` C -> 0 < b -> 0 < delta ->
    (forall x t, F x -> 0 < t < delta ->
      (L (product_vertical_section (exception b) x `&` K (0%R:X) t) <= (eta*omega*t^+n)%:E)%E) ->
    exists J : R, 0 < J /\ forall S : set X, S `<=` F ->
      forall t, 0 < t < delta -> (modulus S t <= (J*real_power t alpha)%:E)%E.
Proof.
move=> alpha0.
have [eta [eta0 [D [D0 compare]]]] := @isakov_2_holder_lens_taylor_comparison R n m r f alpha alpha0.
exists eta; split; first exact eta0.
move=> F b delta F_C b0 delta0 uniform.
pose coefficient i := (D i*b*((r-i)%N`!)%:R).
have coefficient0 i : 0 <= coefficient i by rewrite /coefficient !mulr_ge0 ?D0 ?ltW ?ler0n.
pose J := 1+\sum_(i : 'I_r.+1) coefficient i.
have J0 : 0 < J.
  rewrite /J; apply: lt_le_trans ltr01 _.
  by rewrite lerDl; apply: sumr_ge0=> i _; exact: coefficient0.
have part i : (i<=r)%N -> coefficient i <= J.
  move=> ir; pose j : 'I_r.+1 := @Ordinal r.+1 i (ltac:(by rewrite ltnS)).
  rewrite /J (bigD1 j) //=.
  have remaining : 0 <= \sum_(h : 'I_r.+1 | h != j) coefficient h.
    by apply: sumr_ge0=> h _; exact: coefficient0.
  lra.
exists J; split; first exact J0.
move=> S S_F t /andP[t0 t_delta].
apply: (extended_supremum_least (@whitney_modulusP R n Y (N m) r P S t))=> u.
move=> [[i [y [x [q [ir [Sy [Sx [d0 [dt [norm_eq ->]]]]]]]]]]|->].
  pose d := N n (y-x).
  have small : 0 < d < delta by rewrite d0 (le_lt_trans dt t_delta).
  have Fx := S_F x Sx.
  have Fy := S_F y Sy.
  have err a z : F a -> B a d z -> ~ @isakov_translated_increment_exception R n (exception b) a d z ->
    N m (f zero z-T a z) <= b*((N n (z-a))^+r*real_power (N n (z-a)) alpha).
    move=> Fa near outside; case: (pselect (a=z))=> [<-|different].
    - rewrite isakov_2_taylor_value_at_centre subrr (real_seminorm_zero (inner_norm_real_norm (@euclidean_inner_productP R m)).1).
      exact (mulr_ge0 (ltW b0) (mulr_ge0
        (exprn_ge0 r (inner_norm_nonnegative (@euclidean_inner_productP R n) (a-a)))
        (real_power_nonnegative (N n (a-a)) alpha))).
    exact: (isakov_2_holder_taylor_off_exception (F_C a Fa) different near outside).
  have bound := compare x y b (exception b) d0 (ltW b0) (uniform x d Fx small) (uniform y d Fy small)
    (fun z xz _ => err x z Fx xz) (fun z _ yz => err y z Fy yz) i ir.
  rewrite norm_eq lee_fin in bound.
  have inv0 : 0 <= d^-(r-i)%N by rewrite invr_ge0 exprn_ge0 ?ltW.
  have factor0 : 0 <= ((r-i)%N`!)%:R :> R := ler0n _ _.
  rewrite lee_fin.
  apply: le_trans (ler_wpM2r factor0 (ler_wpM2r inv0 bound)) _.
  have cancel : d^+(r-i)%N*d^-(r-i)%N = 1 by apply: mulfV; exact: (expf_neq0 _ (lt0r_neq0 d0)).
  have product : (D i*b*d^+(r-i)%N*real_power d alpha)*d^-(r-i)%N*((r-i)%N`!)%:R =
      coefficient i*real_power d alpha*(d^+(r-i)%N*d^-(r-i)%N) by rewrite /coefficient; ring.
  rewrite product cancel mulr1.
  exact: (ler_pM (coefficient0 i) (real_power_nonnegative _ _) (part i ir)
    (@real_power_monotone R d t alpha (ltW d0) dt alpha0)).
rewrite lee_fin; exact: (mulr_ge0 (ltW J0) (real_power_nonnegative _ _)).
Qed.

End HolderWhitneyCondition.

(** Giusti (2003), Theorem 10.5, p. 354. Test a single value or
    gradient coordinate of the joint weak limit. Its Hilbert pairing
    is the signed integral of that coordinate against the scalar test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import ModuleQuotient SubspaceCarrier MeasureUP MeasureIntegralUP
  SummableRealFunctionUP.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTraceCoordinatePairing.
Variables (R : realType) (E : choiceType) (J : finType).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation F := (GRing.Lmodule.clone R (E -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R E mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Z := (@giusti_ltwo_null_subspace R E mu hm).
Local Notation Q := (@module_quotient R V Z).
Local Notation pf := (@giusti_ltwo_field_projection R E J mu hm).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R E mu hm).
Local Notation B := (@giusti_product_pairing R Q J Bq).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Definition giusti_10_5_single_coordinate_test (i : J) (test : V) : {ffun J -> V} :=
  [ffun j => if j == i then test else 0].
Local Notation test_at := giusti_10_5_single_coordinate_test.

Theorem giusti_10_5_coordinate_test_pairing (i : J) (test : V) (w : {ffun J -> V}) :
  I (fun x => valF test x*valF (w i) x) (B (pf (test_at i test)) (pf w)).
Proof.
have h := @giusti_ltwo_field_pairing_integral R E J mu hm (test_at i test) w.
have eS : (fun x => \sum_(j : J) valF (test_at i test j) x*valF (w j) x) =
    fun x => valF test x*valF (w i) x.
  apply: funext=> x; rewrite (bigD1 i) //= /giusti_10_5_single_coordinate_test ffunE eqxx.
  rewrite big1 ?addr0 //; move=> j hji.
  rewrite ffunE (negbTE hji).
  have ez := linear0 valF.
  by rewrite ez mul0r.
by rewrite -eS.
Qed.

Theorem giusti_10_5_weak_cluster_coordinate_value (q : nat -> {ffun J -> Q})
    (w : {ffun J -> Q}) (i : J) (test : V) a :
  (forall (j0 : nat) (tests : seq {ffun J -> Q}) (epsilon : R), 0 < epsilon ->
    exists j, (j0 <= j)%N /\ forall y, y \in tests -> `|B y (q j)-B y w| < epsilon) ->
  (forall epsilon : R, 0 < epsilon -> exists j0 : nat, forall j, (j0 <= j)%N ->
    `|B (pf (test_at i test)) (q j)-a| < epsilon) ->
  B (pf (test_at i test)) w=a.
Proof.
move=> hCl hLim.
pose y := pf (test_at i test).
apply/eqP; rewrite -subr_eq0 -normr_le0; apply/ler_addgt0Pr=> epsilon he.
have he2 : 0 < epsilon/2 by rewrite divr_gt0 ?ltr0n.
have [j0 hj0] := hLim _ he2.
have [j [hj hJ]] := hCl j0 [:: y] _ he2.
have hJ0 := hJ y ltac:(by rewrite in_cons eqxx).
have hA := hj0 j hj.
have e : B y w-a=-(B y (q j)-B y w)+(B y (q j)-a) by ring.
rewrite add0r e; apply: le_trans (ler_normD _ _) _.
rewrite normrN.
have e2 : epsilon/2+epsilon/2=epsilon.
  have h : epsilon/2*2=epsilon by rewrite -mulrA mulVf ?mulr1 // pnatr_eq0.
  by move: h; rewrite mulr_natr mulr2n.
have hSum := ltrD hJ0 hA.
by rewrite e2 in hSum; exact: ltW hSum.
Qed.
End BoundaryTraceCoordinatePairing.

(** Giusti (2003), Theorem 10.5, p. 354. A test supported in the
    plateau can be paired either on the half-space or on the local
    patch. This identifies the signed pairings of its weak cluster. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import ModuleQuotient SubspaceCarrier MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP TotalScalarLpUP TotalScalarPairingValue
  TotalLpPairingBound TotalScalarCutoff RestrictedTotalLone ConjugateExponents LpConjugatePair.
From GT2001 Require Import MollificationLpRestriction.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct.
From Giusti2003 Require Import BoundaryTraceCoordinatePairing.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryLocalTracePairing.
Variables (R : realType) (E : choiceType).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable U : set E.
Hypothesis hUM : measure_measurable mu U.
Local Notation nu := (measure_restrict mu U).
Local Notation hn := (measure_restrict_is_measure hm U).
Local Notation lp rho := (total_scalar_lp rho (2:R)%:E).
Local Notation pair rho f g := (total_scalar_pairing rho f g).

Local Lemma giusti_10_5_quadratic_conjugate : is_lp_conjugate_pair (2:R)%:E (2:R)%:E.
Proof.
left; exists 2; split; first by rewrite ltr1n.
split=> //.
have e : (2:R)-1 = 1 by ring.
by rewrite /finite_conjugate_exponent e divr1.
Qed.

Theorem giusti_10_5_supported_trace_pairing (test f : E -> R) :
  lp mu test -> lp mu f -> (forall x, ~ U x -> test x=0) ->
  pair mu test f=pair nu test f.
Proof.
move=> hTest hF hOff.
have hp : (1:R) <= 2 by rewrite ler1n.
have ht := (@gt_7_2_restriction_lp_bound R E mu hm 2 hp U hUM test hTest).1.
have hf := (@gt_7_2_restriction_lp_bound R E mu hm 2 hp U hUM f hF).1.
have hLocal := (@total_lp_pairing_specification_and_bound R E nu hn (2:R)%:E (2:R)%:E test f
  giusti_10_5_quadratic_conjugate ht hf).1.
have hFull := (@total_lp_pairing_specification_and_bound R E mu hm (2:R)%:E (2:R)%:E test f
  giusti_10_5_quadratic_conjugate hTest hF).1.
have h := (@restricted_real_integral_cutoff_iff R E mu hm U _ _ hUM).1 hLocal.
have e : total_scalar_cutoff U (fun x => test x*f x) = fun x => test x*f x.
  apply: funext=> x; case: (pselect (U x))=> hx; first by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // hOff // mul0r.
rewrite e in h.
exact: EFin_inj (measure_integral_unique hFull h).
Qed.

Variable J : finType.
Local Notation F := (GRing.Lmodule.clone R (E -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R E mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Z := (@giusti_ltwo_null_subspace R E mu hm).
Local Notation Q := (@module_quotient R V Z).
Local Notation pf := (@giusti_ltwo_field_projection R E J mu hm).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R E mu hm).
Local Notation B := (@giusti_product_pairing R Q J Bq).
Local Notation test_at := (@giusti_10_5_single_coordinate_test R E J mu hm).

Theorem giusti_10_5_local_cluster_coordinate_pairing (seqF : nat -> {ffun J -> V})
    (w : {ffun J -> V}) (j : J) (test : E -> R) :
  (forall (j0 : nat) (tests : seq {ffun J -> Q}) (epsilon : R), 0 < epsilon ->
    exists i, (j0 <= i)%N /\ forall y, y \in tests -> `|B y (pf (seqF i))-B y (pf w)| < epsilon) ->
  lp mu test -> (forall x, ~ U x -> test x=0) ->
  forall j0 epsilon, 0 < epsilon -> exists i, (j0 <= i)%N /\
    `|pair nu test (valF (seqF i j))-pair nu test (valF (w j))| < epsilon.
Proof.
move=> hCl hTest hOff j0 epsilon he.
pose P : V := @subspace_lift R F S test hTest.
have eP : valF P=test by rewrite /P subspace_liftE.
pose y := pf (test_at j P).
have eB (F0 : {ffun J -> V}) : pair nu test (valF (F0 j))=B y (pf F0).
  have hField := @subspace_valP R F S (F0 j).
  rewrite -giusti_10_5_supported_trace_pairing //.
  have hI := (@total_lp_pairing_specification_and_bound R E mu hm (2:R)%:E (2:R)%:E test (valF (F0 j))
    giusti_10_5_quadratic_conjugate hTest hField).1.
  have hJ := @giusti_10_5_coordinate_test_pairing R E J mu hm j P F0.
  have e : (fun x => valF P x*valF (F0 j) x) = fun x => test x*valF (F0 j) x.
    by apply: funext=> x; rewrite eP.
  rewrite e in hJ.
  exact: EFin_inj (measure_integral_unique hI hJ).
have [i [hi h]] := hCl j0 [:: y] epsilon he.
exists i; split=> //.
have hy : y \in [:: y] by rewrite in_cons eqxx.
rewrite !eB; exact (h y hy).
Qed.
End BoundaryLocalTracePairing.

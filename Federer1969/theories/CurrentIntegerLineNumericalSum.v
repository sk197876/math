(** Federer (1969), 4.1.28, pp. 385–386:
    the actual pointwise sum of integer multiples
    of one unit exterior vector is another
    integer multiple. Absolute summability makes its
    active carrier finite. The original vector sum
    is retained through every covector pairing;
    no replacement vector summation is constructed. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality reals constructive_ereal.
From Federer Require Import Hom RealNormUP GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing PairingLinear
  CurrentCoefficientNorms CurrentMultivectorDual MultivectorDualSealed ContinuousDualUP
  NonnegativeSum NonnegativeSumSupport NumericalSum VitaliNonmeasurableSet
  RealIntegerAbsoluteSumFinite RealIntegerNumericalSum NumericalSumFiniteSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section IntegerLineSum.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variable I : choiceType.
Variables n m : nat.
Local Notation V := (exterior_power (R_n R n) m).
Local Notation A := (A_m (R_n R n) R^o m).
Local Notation M := (@current_vector_mass R h2 n m).
Local Notation hM := (@current_vector_mass_real_norm R h2 n m).

(** Source for [current_integer_line_numerical_sum]:
    the integer-line sum in the proof of
    4.1.28, pp. 385–386, using the
    original scalar sum specification from 4.1.25,
    p. 383. The geometric proof must
    first derive the common line and integer
    coefficients from the preceding tangent comparisons. *)
Theorem current_integer_line_numerical_sum (C : set I)
    (tau eta : V) (w : I -> V) (a : I -> R) :
  M tau = 1 ->
  (forall i, C i -> w i = (a i) *: tau) ->
  (forall i, C i -> @real_integers R (a i)) ->
  (nonnegative_sum C (fun i => (M (w i))%:E) < +oo)%E ->
  (forall phi : A, numerical_sum C (fun i => (pairing (w i) phi)%:E) =
    Some (pairing eta phi)%:E) ->
  exists b : R, @real_integers R b /\ eta = b *: tau.
Proof.
move=> hUnit hLine hInteger hFinite hSum.
have hNorm i : C i -> M (w i) = `|a i|.
  move=> hi; by rewrite (hLine i hi) (real_seminorm_scale hM.1) hUnit mulr1.
have hAbsolute : (nonnegative_sum C (fun i => (`|a i|)%:E) < +oo)%E.
  have hEqual : nonnegative_sum C (fun i => (`|a i|)%:E) =
      nonnegative_sum C (fun i => (M (w i))%:E).
    apply: nonnegative_sum_ext => i hi; by rewrite hNorm.
  by rewrite hEqual.
pose Active := C `&` [set i | a i != 0].
have hActive : finite_set Active :=
  real_integer_absolute_sum_finite_support hInteger hAbsolute.
pose F := fset_set Active.
have hContained i : i \in F -> C i.
  rewrite /F in_fset_set //; by move/set_mem=> [hi _].
have hOff i : C i -> i \notin F -> a i = 0.
  move=> hi hNot; have [hZero | hNonzero] := eqVneq (a i) 0.
    exact: hZero.
  have hMember : i \in F.
    rewrite /F in_fset_set //; apply/mem_set; by split.
  by exfalso; move: hNot; rewrite hMember.
have hVector : eta = \sum_(i <- F) w i.
  apply: (continuous_dual_injective (@current_multivector_continuous_dual R h2 n m)).
  apply: hom_ext => phi; rewrite !MultivectorDual.laws.
  change (pairing_left phi eta = pairing_left phi (\sum_(i <- F) w i)).
  rewrite linear_sum.
  change (pairing eta phi = \sum_(i <- F) pairing (w i) phi).
  have hPairingOff i : C i -> i \notin F -> pairing (w i) phi = 0.
    move=> hi hNot.
    rewrite (hLine i hi) (hOff i hi hNot) scale0r.
    change (pairing_left phi (0 : V) = 0).
    exact: linear0.
  have hFiniteSum := @numerical_sum_real_finite_support R I C F
    (fun i => pairing (w i) phi) hContained hPairingOff.
  have h := hSum phi.
  rewrite hFiniteSum in h.
  exact (esym (congr1 (fun value : option (\bar R) => fine (odflt 0%E value)) h)).
exists (\sum_(i <- F) a i); split.
- apply: real_integer_finite_sum => i hi.
  exact: hInteger i (hContained i hi).
- rewrite hVector scaler_suml; rewrite !big_seq.
  apply: eq_bigr => i hi; exact: hLine i (hContained i hi).
Qed.
End IntegerLineSum.

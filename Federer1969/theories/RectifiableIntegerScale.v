(** Federer (1969), 4.1.28, p. 386:
    signed integer level currents remain in the
    original rectifiable subgroup. Use only its
    zero, addition and inversion laws of 4.1.24;
    arbitrary real scaling is not asserted. *)
From mathcomp Require Import all_boot all_order all_algebra ssrint
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces RectifiableCurrentApproximationUP
  RectifiableCurrentWitnesses RectifiableCurrentNegate RectifiableCurrentAlgebra
  VitaliNonmeasurableSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [rectifiable_current_integer_scale]: finite
    signed integer multiplicity in the original
    level decomposition of 4.1.28, p. 386. *)
Theorem rectifiable_current_integer_scale (R : realType) (h2 : (1+1:R)!=0)
    n m (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (T : @current_space R h2 n U hU m) (c : R) :
  @real_integers R c -> @is_rectifiable_current_supported_in R h2 n m U hU K T ->
  @is_rectifiable_current_supported_in R h2 n m U hU K (c*:T).
Proof.
move=> [j ->] hT.
have hNat : forall q : nat,
    @is_rectifiable_current_supported_in R h2 n m U hU K (q%:R*:T).
  elim=> [|q hQ].
  - rewrite scale0r; exact: rectifiable_current_zero.
  - rewrite -[q.+1]addn1 natrD scalerDl scale1r; exact: rectifiable_current_add hQ hT.
case: j=> q.
- exact: hNat.
- change (@is_rectifiable_current_supported_in R h2 n m U hU K
    ((-(q.+1)%:R : R)*:T)).
  rewrite scaleNr; exact: rectifiable_current_negate (hNat q.+1).
Qed.

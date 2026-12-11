(** Federer (1969), 4.1.28, p. 386:
    finite chart images may be placed in
    one original compact neighbourhood. This is
    immediate monotonicity of the independent
    approximation definition of 4.1.24. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces RectifiableCurrentApproximationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [rectifiable_compact_index_increase]: the
    actual source images are unchanged when
    their target index is increased, supporting
    the finite prefixes in 4.1.28, p. 386. *)
Lemma rectifiable_compact_index_increase (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K L : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (T : @current_space R h2 n U hU m) :
  smooth_compact_carrier K `<=` smooth_compact_carrier L ->
  @is_rectifiable_current_supported_in R h2 n m U hU K T ->
  @is_rectifiable_current_supported_in R h2 n m U hU L T.
Proof.
move=> hKL hT epsilon hEpsilon.
have [Q [[d [Z [hZ [A [f [hImage [hLip [P [hP [hAK hValue]]]]]]]]]] hError]] :=
  hT epsilon hEpsilon.
exists Q; split; last exact: hError.
exists d,Z,hZ,A,f,hImage,hLip,P,hP; split; last exact: hValue.
move=> x hx; exact: hKL (f x) (hAK x hx).
Qed.

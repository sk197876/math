(** Federer (1969), 4.3.8 (1), p. 444, supplied proof detail: an
    n-form a on R^n is the multiple <e_1 ^ ... ^ e_n, a> Omega of the
    volume form Omega = DY_1 ^ ... ^ DY_n of 4.3.1, p. 437, because the
    top exterior power is one-dimensional (1.3.4, p. 16).  Hence
    ||a|| = |<e_1 ^ ... ^ e_n, a>| ||Omega|| with ||Omega|| > 0.  These
    facts give the dominating function in the bounded convergence
    argument for bounded Baire forms phi in 4.3.8 (1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP GrassmannAbbreviations
  FiniteCoordinates FiniteExteriorPowers ExteriorGrading AlternatingForms
  AlternatingPairing PairingLinear ExteriorDeterminant
  EuclideanCoordinateForms TopExteriorNorm CurrentCoefficientNorms
  MapSliceBallForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTopForm.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation Y:=(R_n R n).
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Local Notation Omega:=(map_slice_volume_form h2 n).
Local Notation u:=(e_lambda (@coordinate_basis R n) (ord_tuple n)).

(** Source for [slice_rectifiable_top_unit_pairing]: <e_1 ^ ... ^ e_n,
    Omega> = 1 for Omega = DY_1 ^ ... ^ DY_n, Federer 4.3.1, p. 437,
    by 1.4.5 (dual bases).  Supporting lemma for 4.3.8 (1), p. 444. *)
Lemma slice_rectifiable_top_unit_pairing:pairing u Omega = 1.
Proof.
have hDual:=@euclidean_coordinate_products_dual R h2 n n (Lambda_top n)
  (Lambda_top n).
by rewrite eqxx in hDual.
Qed.

(** Source for [slice_rectifiable_top_coefficient]: the coefficient
    c(a) = <e_1 ^ ... ^ e_n, a> of an n-form a on R^n, supplied detail
    for Federer 4.3.8 (1), p. 444.  Definition. *)
Definition slice_rectifiable_top_coefficient (a:A):R:=pairing u a.
Local Notation c:=slice_rectifiable_top_coefficient.

(** Source for [slice_rectifiable_top_coefficient_linear]: c is linear,
    Federer 1.4.1, p. 18 (the pairing), supplied detail for 4.3.8 (1),
    p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_top_coefficient_linear (s:R) (a b:A):
  c (s*:a+b)=s*c a+c b.
Proof.
by rewrite /c -!pairing_rightE linearP.
Qed.

(** Source for [slice_rectifiable_top_decomposition]: a = c(a) Omega for
    every n-form a on R^n, Federer 1.3.4, p. 16 (the top power is
    one-dimensional) and 4.3.1, p. 437.  Supporting lemma for 4.3.8
    (1), p. 444. *)
Lemma slice_rectifiable_top_decomposition (a:A):a=c a*:Omega.
Proof.
have hu:u!=0.
  apply/eqP=>hu;move:slice_rectifiable_top_unit_pairing.
  by rewrite hu -pairing_leftE linear0=>/eqP;rewrite eq_sym oner_eq0.
apply:pairing_ext=>x.
have[s ->]:=@nonzero_top_vector_spans R h2 Y n (@coordinate_basis R n)
  (@coordinate_basisP R n) u hu x.
rewrite -!pairing_leftE !linearZ !pairing_leftE.
congr (_*:_).
rewrite -[RHS]pairing_rightE linearZ pairing_rightE.
rewrite slice_rectifiable_top_unit_pairing.
exact:(esym (mulr1 _)).
Qed.

(** Source for [slice_rectifiable_top_comass]: ||a|| = |c(a)| ||Omega||
    and ||Omega|| > 0, Federer 1.8.1, p. 38, and 4.3.1, p. 437.
    Supporting lemma for 4.3.8 (1), p. 444. *)
Lemma slice_rectifiable_top_comass (a:A):
  AN a=`|c a|*AN Omega /\ 0<AN Omega.
Proof.
split;first by rewrite {1}(slice_rectifiable_top_decomposition a)
  (real_seminorm_scale hAN.1).
rewrite lt_def (real_seminorm_nonnegative hAN.1) andbT.
apply/eqP=>/(hAN.2 _) h0;move:slice_rectifiable_top_unit_pairing.
by rewrite h0 -pairing_rightE linear0=>/eqP;rewrite eq_sym oner_eq0.
Qed.
End SliceRectifiableTopForm.

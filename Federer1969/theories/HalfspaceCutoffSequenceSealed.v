(** Federer (1969), 4.1.32, p. 393: seal
    the proved smooth approximation of the original
    closed halfspace. The independent side, range and
    smoothness laws are public; no chosen formula
    is available to restriction consumers.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import Hom GrassmannAbbreviations
  HalfspaceCutoffSequenceUP HalfspaceCutoffSequenceExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module Type HalfspaceCutoffSequenceSignature.
(** Source for [value]: the bounded smooth sequence for the
    original closed halfspace in 4.1.32, p. 393. *)
Parameter value:forall (R:realType) n (a:Hom (R_n R n) R^o) (c:R),
  nat->R_n R n->R.
(** Source for [laws]: the independently specified closed-side
    approximation laws, supporting 4.1.32, p. 393. *)
Parameter laws:forall (R:realType) n (a:Hom (R_n R n) R^o) (c:R),
  is_halfspace_cutoff_sequence a c (@value R n a c).
End HalfspaceCutoffSequenceSignature.

Module HalfspaceCutoffSequence:HalfspaceCutoffSequenceSignature.
(** Source for [value]: hide the original smooth cutoff witness
    used for 4.1.32, p. 393. *)
Definition value (R:realType) n (a:Hom (R_n R n) R^o) (c:R):nat->R_n R n->R:=
  projT1 (cid (@halfspace_cutoff_sequence_exists R n a c)).
(** Source for [laws]: existence proves the independent closed-side
    laws of 4.1.32, p. 393. *)
Lemma laws (R:realType) n (a:Hom (R_n R n) R^o) (c:R):
  is_halfspace_cutoff_sequence a c (@value R n a c).
Proof. exact:projT2 (cid (@halfspace_cutoff_sequence_exists R n a c)). Qed.
End HalfspaceCutoffSequence.

(** Federer (1969), 4.2.26, p. 431. Linear combinations of
    admissible currents retain the exact strict superlevel cut in
    the deformation of 4.2.2. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology functions.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain
  CurrentSpaces CurrentIntegrationCriterion CurrentMeasurableRestriction
  CurrentSlicesUP CurrentSliceFlatLength NormalCurrentsUP
  AdmissibleDeformationUP AdmissibleDeformationSuperlevel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationCutoffLinear.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation rep := (@is_integration_representable_current R h2 n m Full
  hFull).
Local Notation normal := (@is_normal_current R h2 n Full hFull m).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation hc := (@admissible_weight_continuous R n u hu).
Local Notation upper r := (@current_slice_strict_superlevel R n Full u r).
Local Notation lower r := (@current_slice_closed_sublevel R n Full u r).
Local Notation hUpper T hT r :=
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc m T hT r).
Local Notation hLower T hT r :=
  (@current_slice_closed_sublevel_measurable R h2 n Full hFull u hc m T hT r).
Local Notation Tr T hT r :=
  (@current_measurable_restriction R h2 n m Full hFull T hT
    (upper r) (hUpper T hT r)).
Local Notation Dr T hT r :=
  (@current_measurable_restriction R h2 n m Full hFull T hT
    (lower r) (hLower T hT r)).

(** Source for [nu_admissible_cutoff_complement]: the strict
    superlevel cutoff of Federer 4.2.2, p. 397 is the complement
    of the closed sublevel cutoff of 4.2.1, p. 396. *)
Local Lemma nu_admissible_cutoff_complement (T : C) (hT : rep T) r :
  Tr T hT r = T - Dr T hT r.
Proof.
have e := @current_measurable_restriction_complement_pair R h2 n m
  Full hFull T hT (lower r) (upper r) (hLower T hT r) (hUpper T hT r).
have ed : T = Dr T hT r + Tr T hT r.
  apply: e => z.
  change ((u (set_val z) <= r) <-> ~ (r < u (set_val z))).
  rewrite leNgt; split; by move=> /negP.
symmetry; apply/eqP; rewrite subr_eq; apply/eqP.
by rewrite addrC.
Qed.

(** Source for [nu_admissible_cutoff_linear]: the superlevel
    cutoff used for modular deformation in Federer 4.2.26,
    p. 431, preserves the normal-current linear combination of
    Federer 4.2.1, p. 396. *)
Lemma nu_admissible_cutoff_linear (T S : C) (c r : R)
    (hTN : normal T) (hSN : normal S)
    (hT : rep T) (hS : rep S) (hTS : rep (c *: T + S)) :
  Tr (c *: T + S) hTS r = c *: Tr T hT r + Tr S hS r.
Proof.
rewrite !nu_admissible_cutoff_complement.
rewrite (@current_sublevel_restriction_normal_linear
  R h2 n m Full hFull u hc T S hTN hSN c r hT hS hTS).
by rewrite scalerBr opprD addrACA.
Qed.
End NuDeformationCutoffLinear.

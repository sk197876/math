(** Federer (1969), 4.5.8, pp. 481-482: two facts for the density
    formula "T = E^n restricted gamma".  First, the masses in 4.3.2 (2),
    p. 438, are upper integrals: M(P restricted beta) =
    ||P||(|beta|) for a 0-current P representable by integration and
    beta in D^0 (4.1.7, p. 356; ||P restricted beta|| = |beta| ||P||,
    NormalTopScalarVariation.v).  Second, the cutoffs beta_j of p. 481
    increase along j = 2^k, which allows monotone convergence (2.4.7,
    p. 84) in the limit j -> oo.  Supplied proof details. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  AlternatingZero CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentContraction SmoothTestSpaces SmoothTestEvaluation
  NormalisedCurrentSealed MeasureUP MeasureDensityUP MeasureSubsetIntegral
  PartialFunctionUP SummableRealFunctionUP CurrentMassSealed
  CurrentMassRepresentation NormalTopCutoff NormalTopSlab
  CurrentIntegrationCriterion NormalTopSlabForm NormalTopScalarVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityUpper.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DT m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation tval := (@current_test_value R h2 (n + 1) setT hU 0).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation var m P hP :=
  (@NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP).
Local Notation M0 := (@CurrentMass.value R h2 (n + 1) 0 setT hU).

(** Source for [normal_top_contraction_mass]: M(P restricted beta) =
    ||P restricted beta||(R^{n+1}) = ||P||(|beta|) for a 0-current P
    representable by integration and beta in D^0(R^{n+1}), Federer
    4.1.7, p. 356 (||T restricted beta|| = |beta| ||T||) and 4.1.5,
    p. 350 (M(T) = ||T||(U)), as used with 4.3.2 (2), p. 438, in 4.5.8,
    p. 482.  Supplied proof detail. *)
Lemma normal_top_contraction_mass (P : C 0) (hP : rep 0 P) (beta : DT 0) :
  M0 (@current_contraction R h2 (n + 1) 0 0 setT hU
    (smooth_test_inclusion (@current_smooth_space_laws R h2 (n + 1) setT hU
      0) beta) P) =
  measure_subset_upper_integral (var 0 P hP) setT
    (real_total_integrand (fun x : UT =>
      `|zero_form_value (tval beta (set_val x))|)).
Proof.
have [hB hD] := @normal_top_scalar_contraction_variation R h2 n 0 P hP beta.
by rewrite (current_represented_mass_total hB) hD.
Qed.

End NormalTopDensityUpper.

(** Source for [normal_top_cutoff_doubling]: the cutoffs beta_j of
    Federer 4.5.8, p. 481, satisfy beta_(2^k) <= beta_(2^(k+1)), because
    beta_(2^(k+1))(t) = 1 for |t| <= 2^(k+1) and beta_(2^k)(t) = 0 for
    |t| >= 2 2^k.  Supplied proof detail; it replaces the monotonicity
    of beta_j in j (which the book's alpha[log(|r|/j)] has, alpha being
    decreasing) because the sealed interface of the 3.1.13 profile
    (NormUnitBump.profile_laws) records only its range, plateau and
    support, not its monotonicity. *)
Lemma normal_top_cutoff_doubling (R : realType) (k : nat) (t : R) :
  normal_top_cutoff (2 ^ k) t <= normal_top_cutoff (2 ^ k.+1) t.
Proof.
have hk : (0 < 2 ^ k)%N by rewrite expn_gt0.
have hk1 : (0 < 2 ^ k.+1)%N by rewrite expn_gt0.
case: (lerP `|t| (2 ^ k.+1)%:R) => ht.
  rewrite (normal_top_cutoff_inner hk1 ht).
  by have /andP[_ ->] := normal_top_cutoff_range (2 ^ k) t.
rewrite (normal_top_cutoff_outer hk); last first.
  by apply: ltW; rewrite -natrM -expnS.
by have /andP[-> _] := normal_top_cutoff_range (2 ^ k.+1) t.
Qed.

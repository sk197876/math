(** Federer (1969), 4.5.8, p. 481: the cutoff functions of the
    proof of 4.5.8.
    "We choose alpha in E^0(R) with alpha(t) = 1 for t <= 0,
    alpha(t) = 0 for t >= 1, 1 > alpha(t) > 0 and 0 > alpha'(t) > -2
    for 0 < t < 1, and define beta_j in D^0(R) for j = 1, 2, 3, ... so
    that beta_j(r) = alpha[log(|r|/j)] for 0 <> r in R, hence
    beta_j(r) = 1 for |r| <= j, beta_j(r) = 0 for |r| >= j e,
    0 <= beta_j(r) <= 1 and |r beta_j'(r)| <= 2 for r in R."
    This file defines cutoffs beta_j with the listed properties of
    value and support, with the plateau [-j,j] and the support bound
    2j in place of j e, and proves that they are of class infinity.
    Divergence: beta_j(r) = gamma(|r|/j), where gamma is the smooth
    radial profile of 3.1.13 (NormUnitBump.profile), instead of
    alpha[log(|r|/j)].  Reason: the profile is already proved smooth
    in the library, while alpha o log o |.| would need a separate
    smoothness proof at 0.  The proof of 4.5.8 uses only the plateau,
    the bounded support, the range [0,1] and a bound of |r beta_j'(r)|
    independent of j; the constant 2 of the book is not used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import Hom RealNormUP ScalarCoefficients
  NormDifferentialUP NormHigherCurveDerivativeUP ContinuousMultilinearUP
  ContinuousMultilinearSealed NormClassHigherUP NormUnitBumpUP
  NormUnitBumpSealed NormRegularity NormRegularityOperations
  NormRegularityLinearMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NormalTopCutoff.
Variable R : realType.
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).

(** Source for [normal_top_scalar_squared_bilinear]: the product
    (s,t) |-> s t is a bounded bilinear form whose diagonal is |t|^2,
    so the radial bump of Federer 3.1.13, p. 224, exists on the scalar
    line; used for beta_j of 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_scalar_squared_bilinear :
  norm_squared_bilinear_form NA (fun s t : R^o => s * t).
Proof.
split.
- split; first exact: scalar_bilinear.
  exists 1; split; first exact: ler01.
  by move=> s t; rewrite normrM mul1r.
- by move=> t; rewrite -normrX (ger0_norm (sqr_ge0 t)) expr2.
Qed.

Local Notation hB := normal_top_scalar_squared_bilinear.
Local Notation mu :=
  (@NormUnitBump.value R R^o NA (fun s t : R^o => s * t) hNA hB).
Local Notation gamma := (@NormUnitBump.profile R).
Local Notation hgamma := (@NormUnitBump.profile_laws R).

(** Source for [normal_top_cutoff]: the cutoffs beta_j, "beta_j(r) =
    alpha[log(|r|/j)]", Federer 4.5.8, p. 481.  Definition, with the
    recorded divergence: beta_j(r) = gamma(|r|/j) for the smooth radial
    profile gamma of 3.1.13, p. 224.  For j = 0 the value is gamma(0)
    = 1; the proof uses j = 1, 2, 3, ... *)
Definition normal_top_cutoff (j : nat) (r : R) : R := gamma (`|r| / j%:R).

(** Source for [normal_top_cutoff_range]: "0 <= beta_j(r) <= 1 ... for
    r in R", Federer 4.5.8, p. 481.  Direct formalisation. *)
Lemma normal_top_cutoff_range j r : 0 <= normal_top_cutoff j r <= 1.
Proof. exact: (scalar_radial_cutoff_range hgamma). Qed.

(** Source for [normal_top_cutoff_inner]: "beta_j(r) = 1 for |r| <= j",
    Federer 4.5.8, p. 481.  Direct formalisation. *)
Lemma normal_top_cutoff_inner j r :
  (0 < j)%N -> `|r| <= j%:R -> normal_top_cutoff j r = 1.
Proof.
move=> hj hr; apply: (scalar_radial_cutoff_lower hgamma).
by rewrite ler_pdivrMr ?ltr0n // mul1r.
Qed.

(** Source for [normal_top_cutoff_outer]: "beta_j(r) = 0 for |r| >= j
    e", Federer 4.5.8, p. 481, with 2 j in place of j e (recorded
    divergence).  Direct formalisation. *)
Lemma normal_top_cutoff_outer j r :
  (0 < j)%N -> 2 * j%:R <= `|r| -> normal_top_cutoff j r = 0.
Proof.
move=> hj hr; apply: (scalar_radial_cutoff_upper hgamma).
by rewrite ler_pdivlMr ?ltr0n.
Qed.

(** Source for [normal_top_cutoff_eventually]: for fixed r the cutoffs
    beta_j(r) equal 1 for all large j, the pointwise convergence behind
    "S_j -> S" in the proof of Federer 4.5.8, p. 481.  Supplied proof
    detail. *)
Lemma normal_top_cutoff_eventually r :
  exists J : nat, forall j, (J <= j)%N -> normal_top_cutoff j r = 1.
Proof.
exists (Num.truncn `|r|).+1 => j hj.
apply: normal_top_cutoff_inner; first exact: leq_trans hj.
apply: (le_trans (ltW (truncnS_gt _))).
by rewrite ler_nat.
Qed.

(** Source for [normal_top_cutoff_bump]: beta_j(r) = mu(r/j) for the
    radial bump mu(x) = gamma(|x|) on the scalar line, Federer 3.1.13,
    p. 224; this identity carries the smoothness of mu over to beta_j
    in 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_cutoff_bump j r :
  normal_top_cutoff j r = mu (r * (j%:R)^-1).
Proof.
rewrite NormUnitBump.profile_formula /normal_top_cutoff normrM normfV.
by rewrite (ger0_norm (ler0n _ j)).
Qed.

(** Source for [normal_top_cutoff_class]: "beta_j in D^0(R)", the
    cutoffs are of class infinity, Federer 4.5.8, p. 481, for the
    profile of 3.1.13, p. 224.  Direct formalisation of the smoothness
    assertion (class k for every k). *)
Lemma normal_top_cutoff_class j k :
  norm_class hNA hNA (fun _ => True) (normal_top_cutoff j) k.
Proof.
have -> : normal_top_cutoff j =
    (fun r => mu (@scalar_coefficient_linear_map R R^o (j%:R)^-1 r)).
  by apply: funext => r; rewrite normal_top_cutoff_bump.
apply: (@norm_class_compose_on R R^o R^o R^o NA NA NA hNA hNA hNA
  (fun _ => True) (fun _ => True)) => //.
  apply: norm_class_linear.
    move=> x _; exists 1; split; first exact: ltr01.
    by [].
  exists `|(j%:R : R)^-1|; split; first exact: normr_ge0.
  by move=> h; rewrite /= normrM mulrC.
exact: (@NormUnitBump.smooth R R^o NA (fun s t : R^o => s * t) hNA hB
  _ _ _ (fun i => @ContinuousMultilinear.laws R i R^o R^o NA NA hNA hNA)).
Qed.

End NormalTopCutoff.

(** Federer (1969), 4.2.16, p. 414, the case m = 0 of the proof of (1):
    "(T restricted E_r)(1) = lim_(i -> oo) (Q_i restricted E_r)(1) in Z
    for L^1 almost all r".  For a zero dimensional current S with
    compact support, the number S(1) of 4.1.8, p. 361, is the value
    S(gamma) on any test form gamma which equals one on an open set
    containing spt S (4.1.1, pp. 344–345).

    This file fixes a test form gamma with values in [0,1] which equals one
    on an open set W containing the compact set K, and proves:
    |S(gamma)| <= M(S) for every zero dimensional S; (boundary B)(gamma) =
    0 for every one dimensional B with compact support in W; S(gamma) is
    an integer if S is a finite integer combination of point masses at
    points of K (4.1.24, p. 381), and also if S is the restriction of such
    a combination, or of any member of I_(0,K)(R^n), to a closed set
    (4.1.7, p. 356); a real number which can be approximated arbitrarily
    well by integers is an integer.  The last fact is the step
    "lim_i (Q_i restricted E_r)(1) in Z" of the proof. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws AlternatingForms AlternatingZero
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentBoundarySupport CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentGlobalComassSealed CurrentGlobalComassBound CurrentZeroCovectorMaps
  CurrentCoefficientNorms CurrentCompactSmoothValue
  CurrentCompactSmoothAgreement CurrentCompactBoundarySmooth
  CurrentCompactBoundaryTotal CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMeasurableRestriction CurrentDirac
  CurrentPointEvaluation PolyhedralCurrentUnion IntegralCurrentClassesUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableZeroPolyhedral ZeroRectifiableCompactIndex
  AdmissibleDeformationRectifiableZero CurrentChartRestrictionResidual
  MeasureUP MeasureBasic MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralClosureIntegers.
Variable R : realType.

(** Source for [integral_closure_integer_small]: Federer 4.2.16,
    p. 414, the integers Z in "(T restricted E_r)(1) = lim_i (Q_i
    restricted E_r)(1) in Z".  Supporting lemma: an integer k with
    |k| < 1 in R is zero. *)
Lemma integral_closure_integer_small (k : int) : `|(k%:~R : R)| < 1 -> k = 0.
Proof.
rewrite -intr_norm ltrz1 => hk.
have h0 : `|k| = 0 by apply/eqP; rewrite eq_le normr_ge0 andbT -ltzD1.
by apply/eqP; rewrite -normr_eq0 h0.
Qed.

(** Source for [integral_closure_integer_closed]: Federer 4.2.16,
    p. 414: "(T restricted E_r)(1) = lim_(i -> oo) (Q_i restricted
    E_r)(1) in Z".  Supporting lemma (paraphrase): Z is closed in R; a
    real number x such that for every epsilon > 0 some integer lies within
    epsilon of x is an integer. *)
Lemma integral_closure_integer_closed (x : R) :
  (forall epsilon, 0 < epsilon -> exists z : int, `|x - z%:~R| < epsilon) ->
  exists z : int, x = z%:~R.
Proof.
move=> hApprox.
have hHalf : 0 < (2 : R)^-1 by rewrite invr_gt0.
have [z hz] := hApprox _ hHalf.
exists z; apply/eqP; rewrite -subr_eq0 -normr_eq0.
apply: contrapT => hNot.
have hNonzero : `|x - z%:~R| != 0 by apply/negP.
have hPositive : 0 < `|x - z%:~R| by rewrite lt_def hNonzero normr_ge0.
have hMin : 0 < Num.min `|x - z%:~R| (2^-1) by rewrite lt_min hPositive.
have [w hw] := hApprox _ hMin.
have hwz : w = z.
  have hDiff : (w - z)%:~R = (x - z%:~R) - (x - w%:~R) :> R.
    by rewrite intrB opprB [in RHS]addrC [in RHS]addrA subrK.
  apply/eqP; rewrite -subr_eq0; apply/eqP.
  apply: integral_closure_integer_small.
  rewrite hDiff (le_lt_trans (ler_normB _ _)) //.
  have hw' : `|x - w%:~R| < 2^-1.
    by rewrite (lt_le_trans hw) // ge_min lexx orbT.
  by rewrite [X in _ < X](splitr 1) mul1r; exact: ltrD hz hw'.
move: hw; rewrite hwz lt_min ltxx.
by [].
Qed.
End IntegralClosureIntegers.

Section IntegralClosureZeroTotal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation UT := (current_domain R n Full).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation DT := (@current_test_space R h2 n Full hFull 0%N).
Local Notation value := (@current_test_value R h2 n Full hFull 0%N).
Local Notation action := (@current_value R h2 n Full hFull 0%N).
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation point := (@dirac_current R h2 n Full hFull).
Local Notation ZPoint K := (int * {x : X | smooth_compact_carrier K x})%type.
Local Notation psum K s := (@compact_integer_point_sum R h2 n Full hFull K s).
Local Notation Representable k :=
  (@is_integration_representable_current R h2 n k Full hFull).
Local Notation mu T hT :=
  (@NormalisedCurrent.measure R h2 n 0%N Full hFull T hT).
Local Notation restrict T hT A hA :=
  (@current_measurable_restriction R h2 n 0%N Full hFull T hT A hA).

Variable K : Index.
Variable gamma : DT.
Variable W : set X.
Hypothesis hW : @open XT W.
Hypothesis hKW : smooth_compact_carrier K `<=` W.
Hypothesis hRange : forall x,
  0 <= @current_zero_form_coefficient R n (value gamma x) <= 1.
Hypothesis hOne : forall x, W x -> value gamma x = @zero_form R X R^o 1.

(** Source for [integral_closure_zero_value_mass]: Federer 4.1.7,
    p. 358, M(S) = sup {S(phi) : M(phi) <= 1}, used in 4.2.16, p. 414,
    for |(T - Q_i) restricted E_r)(1)|.  Supporting lemma: since
    0 <= gamma <= 1, |S(gamma)| <= M(S) for every zero dimensional
    current S. *)
Lemma integral_closure_zero_value_mass (S : C 0%N) :
  (`|action S gamma|%:E <= M 0%N S)%E.
Proof.
apply: current_mass_unit_absolute.
apply: ((@current_global_comass_bound R h2 n 0%N Full (value gamma) 1).2)
  => z _.
rewrite current_zero_form_coefficient_norm (ger0_norm (andP (hRange z)).1).
exact: (andP (hRange z)).2.
Qed.

(** Source for [integral_closure_zero_value_boundary]: Federer 4.1.7,
    p. 356, (boundary B)(phi) = B(d phi), and 4.1.8, p. 361, the value
    S(1); used in 4.2.16, p. 414, for the term boundary (B restricted
    E_r) of the decomposition given by 4.2.1, p. 396.  Supporting lemma:
    if B has compact support in W, then (boundary B)(gamma) =
    (boundary B)(1) = B(d 1) = 0. *)
Lemma integral_closure_zero_value_boundary (B : C 1%N)
    (hCompact : @compact XT [set x | spt 1%N B x]) :
  spt 1%N B `<=` W -> action (bd 0%N B) gamma = 0.
Proof.
move=> hBW.
have hSW : spt 0%N (bd 0%N B) `<=` W.
  by move=> x hx; apply: hBW; exact: current_boundary_support_subset hx.
rewrite (@current_compact_total_cutoff R h2 n Full hFull (bd 0%N B)
  (current_compact_boundary_compact hCompact) gamma W hW hSW
  (fun _ _ => Logic.I) hOne).
exact: current_compact_boundary_total_zero.
Qed.

(** Source for [integral_closure_zero_value_point_sum]: Federer
    4.1.24, p. 381, P_0 consists of the finite sums of integer multiples
    of point masses delta_x, and 4.1.7, p. 359, delta_x(phi) = phi(x);
    used for "Q_i in P_0(R^n)" in 4.2.16, p. 414.  Supporting lemma:
    for a finite integer combination S of point masses at points of K,
    S(gamma) is an integer. *)
Lemma integral_closure_zero_value_point_sum (s : seq (ZPoint K)) :
  exists z : int, action (psum K s) gamma = z%:~R.
Proof.
elim: s => [|p s [z hz]].
  exists 0; rewrite /compact_integer_point_sum big_nil.
  change (current_point_evaluation gamma 0 = 0%:~R).
  by rewrite linear0.
exists (p.1 + z); rewrite /compact_integer_point_sum big_cons.
rewrite raddfD hom_addE current_value_scale dirac_current_evaluation.
rewrite hOne; last exact: hKW _ (proj2_sig p.2).
by rewrite zero_formK hz intrD mulr1.
Qed.

(** Source for [integral_closure_zero_point_sum_closed]: Federer 4.1.7,
    p. 356, the restriction T restricted A, and 4.1.24, p. 381; used for
    "(Q_i restricted E_r)(1) in Z" in 4.2.16, p. 414, where E_r is
    closed.  Supporting lemma: the restriction of a finite integer
    combination of point masses at points of K to a closed set E is the
    sum of the terms with centre in E, by the support splitting of 4.2.2
    ([current_measurable_restriction_open_split]) applied to the open
    complement; hence its value on gamma is an integer. *)
Lemma integral_closure_zero_point_sum_closed (s : seq (ZPoint K))
    (E : set X) (hE : @closed XT E) (hP : Representable 0%N (psum K s))
    (hA : measure_measurable (mu (psum K s) hP) [set z : UT | E (set_val z)]) :
  exists z : int,
    action (restrict (psum K s) hP [set z : UT | E (set_val z)] hA) gamma =
      z%:~R.
Proof.
pose a := fun p : ZPoint K => `[< E (proj1_sig p.2) >].
pose Pin := psum K (seq.filter a s).
pose Pout := psum K (seq.filter (predC a) s).
have hSplit : psum K s = Pout + Pin.
  rewrite /Pin /Pout /compact_integer_point_sum !big_filter addrC.
  exact: bigID.
have hOut : spt 0%N Pout `<=` ~` E.
  apply: compact_integer_point_sum_support => p hp.
  have := seq_in_filter_pred hp.
  by rewrite /= => /asboolPn.
have hIn : forall x, spt 0%N Pin x -> ~ (~` E) x.
  move=> x hx hNot; apply: hNot.
  apply: (compact_integer_point_sum_support _ hx) => p hp.
  exact/asboolP/(seq_in_filter_pred hp).
have hO : @open XT (~` E) := closed_openC hE.
pose hAc := measure_measurable_complement hA.
have hOpen := @current_measurable_restriction_open_split R h2 n 0%N Full
  hFull (psum K s) hP (~` E) hO hAc Pout Pin hSplit hOut hIn.
have hResidual := current_restriction_residual_complement hA.
set rA := restrict (psum K s) hP [set z : UT | E (set_val z)] hA.
have hDiff : psum K s - rA = Pout by rewrite /rA hResidual; exact: hOpen.
have hRA : rA = psum K s - Pout by rewrite -hDiff opprB addrC subrK.
have hEqual : rA = Pin by rewrite hRA hSplit addrC addKr.
rewrite hEqual.
exact: integral_closure_zero_value_point_sum.
Qed.

(** Source for [integral_closure_zero_integral_closed]: Federer
    4.2.16, p. 414: "In case m = 0, then Q_i in P_0(R^n)", with
    I_(0,K)(R^n) = R_(0,K)(R^n) = P_(0,K)(R^n) by 4.1.24, p. 381.
    Supporting lemma: for Q in I_(0,K)(R^n) and a closed set E, the value
    of Q restricted to E on gamma is an integer. *)
Lemma integral_closure_zero_integral_closed (Q : C 0%N)
    (hIntegral : @is_integral_current_supported_in R h2 n Full hFull 0%N K Q)
    (E : set X) (hE : @closed XT E) (hQ : Representable 0%N Q)
    (hA : measure_measurable (mu Q hQ) [set z : UT | E (set_val z)]) :
  exists z : int,
    action (restrict Q hQ [set z : UT | E (set_val z)] hA) gamma = z%:~R.
Proof.
have hPoly := (@rectifiable_zero_polyhedral_iff R h2 n Full hFull K Q).1
  hIntegral.
have [s hs] := @integral_polyhedral_zero_point_sum_in_support_index R h2 n
  Full hFull K Q (ex_intro _ K hPoly) (rectifiable_current_support hIntegral).
subst Q.
exact: integral_closure_zero_point_sum_closed.
Qed.
End IntegralClosureZeroTotal.

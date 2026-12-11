(** Federer (1969), 4.2.25, p. 421, assertion (e), with 4.1.7,
    pp. 357-358: if M(A) + M(D) = M(A + D) < oo, then
    spt A c spt(A + D).

    By 4.1.7, p. 358, "If M(T) < oo, then T is representable by
    integration" and then "M(T) = ||T||(U)"; the variation measure of
    the restriction to an open set V is the trace of ||T|| on V.  If
    A + D vanishes on V, then ||A + D||(V) = 0 and, by the
    subadditivity of variation measures,
      ||A||(U) + ||D||(U) = ||A + D||(U ~ V) <= ||A||(U ~ V)
        + ||D||(U ~ V),
    hence ||A||(V) = 0.  This is the support inclusion used for a
    decomposition T = Q + (T - Q) with N(T) = N(Q) + N(T - Q) in the
    proof of assertion (e). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentMassBasic CurrentMassFiniteAlgebra CurrentMassRepresentation
  CurrentFiniteMassTriangle
  CurrentFiniteMassRepresentation CurrentMassZeroDetection
  CurrentOpenRestriction CurrentOpenRestrictionSupport
  CurrentSupportExtensionality CurrentWholeSupportClosed
  CurrentVariationSubadditive MeasureUP MeasureBasic RadonMeasureUP
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableSubmanifoldPart.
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
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation rep p T :=
  (@is_integration_representable_current R h2 n p Full hFull T).
Local Notation mu p T hT :=
  (@NormalisedCurrent.measure R h2 n p Full hFull T hT).

(** Source for [submanifold_part_open_interior]: Federer 4.1.7,
    p. 358, "||T||(U)" for open subsets of R^n: every open subset of
    R^n is an open domain of currents.  Supporting lemma. *)
Lemma submanifold_part_open_interior (V : set X) :
  @open XT V -> forall x, V x -> norm_domain_interior NX V x.
Proof.
move=> hV x hx; apply/(@norm_domain_interior_neighbourhood R X NX hNX V x).
by rewrite openE in hV; exact: hV.
Qed.

(** Source for [submanifold_part_variation_open]: Federer 4.1.7,
    p. 358, "If M(T) < oo, then T is representable by integration"
    and "M(T) = ||T||(U)", applied to the restriction of T to an open
    set V: ||T||(V) = M(T restricted to V), and ||T||(V) = 0 if V
    does not meet spt T.  Supporting lemma. *)
Lemma submanifold_part_variation_open p (T : C p) (hT : rep p T)
    (V : set X) (hV : @open XT V) :
  (forall x, V x -> ~ spt p T x) ->
  mu p T hT [set z : UT | V (set_val z)] = 0%E.
Proof.
move=> hOut.
pose hVi := submanifold_part_open_interior hV.
have hVU : V `<=` Full by [].
rewrite -(@current_variation_open_restriction_mass R h2 n p Full hFull V hVi
  hVU T hT).
suff -> : @current_open_restriction R h2 n p V Full hVi hFull hVU T = 0.
  exact: current_mass_zero.
apply/(@current_empty_support_iff_zero R h2 n p V hVi).
rewrite (@current_open_restriction_support R h2 n p V Full hVi hFull hVU T).
by move=> x [hx hxT]; exact: hOut x hx hxT.
Qed.

(** Source for [submanifold_part_support]: Federer 4.2.25, p. 421,
    assertion (e), with 4.1.7, p. 358: if M(A) + M(D) = M(A + D) < oo,
    then spt A c spt(A + D).  Supporting lemma: with V = R^n ~
    spt(A + D) and the variation measures of 4.1.7, ||A + D||(V) = 0
    and ||A + D|| <= ||A|| + ||D|| give ||A||(V) = 0. *)
Lemma submanifold_part_support p (A D : C p) :
  (M p A < +oo)%E -> (M p D < +oo)%E ->
  M p (A + D) = (M p A + M p D)%E -> spt p A `<=` spt p (A + D).
Proof.
move=> hAf hDf hE x hxA; apply/not_notP=> hx.
pose V := ~` spt p (A + D).
have hV : @open XT V.
  exact/closed_openC/(@current_whole_support_closed R h2 n p hFull).
have hSf : (M p (A + D) < +oo)%E by rewrite hE lte_add_pinfty.
have hA := @current_finite_mass_representation R h2 n p Full hFull A hAf.
have hD := @current_finite_mass_representation R h2 n p Full hFull D hDf.
have hS := @current_finite_mass_representation R h2 n p Full hFull
  (A + D) hSf.
pose W := [set z : UT | V (set_val z)].
have hW : open W.
  apply: open_comp=> [z _|]; last exact: hV.
  exact: initial_continuous.
have hS0 : mu p (A + D) hS W = 0%E.
  exact: submanifold_part_variation_open hV (fun y hy => hy).
have hmA := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull A hA)).
have hmD := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull D hD)).
have hrA := distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull A hA)).
have hrD := distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull D hD)).
have hrS := distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull (A + D) hS)).
have eA := @current_represented_mass_total R h2 n p Full hFull A hA.
have eD := @current_represented_mass_total R h2 n p Full hFull D hD.
have eS := @current_represented_mass_total R h2 n p Full hFull (A + D) hS.
rewrite (radon_open_measurable hrA hW) setTI in eA.
rewrite (radon_open_measurable hrD hW) setTI in eD.
rewrite (radon_open_measurable hrS hW) setTI hS0 add0e in eS.
have hsub := @current_variation_subadditive R h2 n p Full hFull A D hA hD hS
  (setT `\` W).
set a1 := mu p A hA W in eA; set a2 := mu p A hA (setT `\` W) in eA hsub.
set d1 := mu p D hD W in eD; set d2 := mu p D hD (setT `\` W) in eD hsub.
have ha1 : (0 <= a1)%E := measure_nonnegative hmA _.
have ha2 : (0 <= a2)%E := measure_nonnegative hmA _.
have hd1 : (0 <= d1)%E := measure_nonnegative hmD _.
have hd2 : (0 <= d2)%E := measure_nonnegative hmD _.
have ha2f : a2 \is a fin_num.
  rewrite ge0_fin_numE //; apply: le_lt_trans hAf.
  by rewrite eA leeDr.
have hd2f : d2 \is a fin_num.
  rewrite ge0_fin_numE //; apply: le_lt_trans hDf.
  by rewrite eD leeDr.
have hle : (a1 + d1 + (a2 + d2) <= 0 + (a2 + d2))%E.
  rewrite add0e addeACA -eA -eD -hE eS; exact: hsub.
rewrite leeD2rE ?fin_numD ?ha2f ?hd2f // in hle.
have ha10 : a1 = 0%E.
  apply/eqP; rewrite eq_le ha1 andbT; apply: le_trans hle.
  by rewrite leeDl.
have hRA : @current_open_restriction R h2 n p V Full
    (submanifold_part_open_interior hV) hFull (fun _ _ => I) A = 0.
  apply: current_mass_zero_implies_zero.
  by rewrite (@current_variation_open_restriction_mass R h2 n p Full hFull V
    (submanifold_part_open_interior hV) (fun _ _ => I) A hA).
have hE0 := (@current_empty_support_iff_zero R h2 n p V
  (submanifold_part_open_interior hV) _).2 hRA.
rewrite (@current_open_restriction_support R h2 n p V Full
  (submanifold_part_open_interior hV) hFull (fun _ _ => I) A) in hE0.
exact: hE0 x (conj hx hxA).
Qed.
End IndecomposableSubmanifoldPart.

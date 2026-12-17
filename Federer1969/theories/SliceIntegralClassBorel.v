(** Federer (1969), 4.3.6, p. 443: for the use of Fubini in the
    induction on the target dimension, integral currents form a
    Borel subset of the real flat space with a retract index.
    Use the relative closure of 4.2.16(1) and the compact
    normal-mass sublevels of 4.2.17(1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces NormalCurrentsUP CurrentNormalMass NormalCurrentFiniteMass
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralClosureStatements
  IntegralClosureUnconditional CurrentFlatNorm FlatCurrentSpaces
  FlatCompactnessStatement FlatCompactnessCauchy FlatCompactnessTheorem
  LipschitzNeighbourhoodRetractUP TopologicalBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralClassBorel.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Variable K : smooth_compact_set hNX Full.
Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R XT Full
  (smooth_compact_carrier K).
Local Notation FM := (real_norm_metric_space
  (@flat_current_norm_is_norm R h2 n m Full hFull K)).
Local Notation inc := (@flat_current_inclusion R h2 n m Full hFull K).
Local Notation Int := (@is_integral_current_supported_in R h2 n Full hFull m K).
Local Notation Nmass := (@current_normal_mass R h2 n Full hFull m).
Local Notation NS c := (@flat_compactness_normal_set R h2 n m K c).

(** Source for [slice_integral_class_borel]: the measurable class used
    in the induction from 4.3.5 to Federer 4.3.6, p. 443. Write it
    as a countable union of intersections of closed sets, by
    4.2.16(1), p. 413, 4.2.17(1), p. 414, and 2.2.1(2), pp. 59–60.
    Supporting lemma. *)
Theorem slice_integral_class_borel : borel_set [set z : FM | Int (inc z)].
Proof.
pose A := [set z : FM | Int (inc z)].
pose E j := closure A `&` NS (j%:R).
have hClosed j : closed (E j).
  apply: closedI; first exact: closed_closure.
  apply: (compact_closed (@metric_hausdorff R [the metricType R of FM])).
  exact: (@federer_4_2_17_1 R h2 n m K j%:R hRet (ler0n R j)).
have hEq : A = \bigcup_(j in [set: nat]) E j.
  apply/seteqP; split.
  - move=> z hz.
    have hN := @integral_current_normal_supported R h2 n Full hFull K m (inc z) hz.
    have hF := @normal_current_finite_normal_mass R h2 n Full hFull m (inc z) hN.1.
    pose a := fine (Nmass (inc z)).
    have h0 := @current_normal_mass_nonnegative R h2 n Full hFull m (inc z).
    have hA : Nmass (inc z) = a%:E.
      by rewrite /a fineK // ge0_fin_numE.
    have ha : 0 <= a by rewrite /a fine_ge0.
    have hj : a < (Num.bound a)%:R := archi_boundP ha.
    exists (Num.bound a)=> //; split; first exact: subset_closure hz.
    split; first exact: hN.
    by rewrite hA lee_fin; exact: ltW hj.
  - move=> z [j _ [hCl [hN _]]].
    apply: (@federer_4_2_16_1_unconditional R h2 n m K hRet (inc z) hN).
    move=> e he.
    pose B := [set w : FM | mdist z w < e].
    have hB : nbhs z B.
      apply: (proj2 (metricType_numDomainType.nbhs_mdistP z _)).
      by exists e.
    have [w [hW hClose]] := hCl B hB.
    exists (inc w); split; first exact: hW.
    change (is_true (mdist z w < e)) in hClose.
    rewrite -(@flat_compactness_inclusion_sub R h2 n m K z w)
      (@flat_current_norm_value R h2 n m Full hFull K (z - w)) lte_fin.
    by rewrite real_norm_metric_distanceE in hClose.
change (borel_set A); rewrite hEq.
apply: (@borel_set_countable_union FM [the choiceType of (nat : Type)] setT E (countableP _))=> j _.
exact: closed_borel_set (hClosed j).
Qed.
End SliceIntegralClassBorel.

(** Federer (1969), 4.5.8, pp. 481-482: the monotone gauge
    M(f) = sup f ||Q|| p^{-1}(spt f) on K(R^n)^+, where
    Q = S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}.  It dominates
    |S(Y_{n+1} ^ p^# phi)| at f = ||phi||, so by 4.1.5, p. 350, the
    functional phi |-> S(Y_{n+1} ^ p^# phi) is a current representable
    by integration ("clearly T is a locally normal current", p. 482).
    Supplied proof detail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws RealMetricBackground InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP MeasureUP MeasureBasic
  RadonMeasureUP FunctionLatticeUP CompactSupportFunctionUP
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopStatement
  NormalTopFunctional NormalTopCoefficient NormalTopIntegrable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopGauge.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation VT := (set_type (setT : set ZT)).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R VT)).
Local Notation point := (@normal_top_point R n).

(** Source for [normal_top_kplus_sup]: a nonnegative continuous function
    f with compact support on R^n is bounded, so sup f exists and is
    nonnegative, Federer 4.5.8, p. 482 (2.5.13, p. 106; compact sets
    are bounded, 2.2.3).  Supporting lemma. *)
Lemma normal_top_kplus_sup (g : VT -> R) :
  Kplus g -> has_sup (range g) /\ 0 <= sup (range g).
Proof.
move=> [[hc hK] hnn].
have hKi : compact (g @` real_function_support g : set (real_line_metric R)).
  by apply: continuous_compact hK; apply: continuous_subspaceT => x; exact: hc.
have hK' : compact (g @` real_function_support g : set R^o) := hKi.
have [B hB] := @filter_ex _ _ proper_pinfty_nbhs _ (compact_bounded hK').
have hsup : has_sup (range g).
  split; first by exists (g (point 0)); exists (point 0).
  exists (Num.max B 0) => _ [v _ <-].
  case: (pselect (real_function_support g v)) => hv.
  - apply: le_trans (ler_norm _) _; rewrite le_max; apply/orP; left.
    by apply: hB; exists v.
  - have hz : g v = 0.
      by apply: contra_notP hv => hgv; apply: subset_closure.
    by rewrite hz le_max lexx orbT.
split; first exact: hsup.
apply: le_trans (hnn (point 0)) _.
by apply: ub_le_sup; [exact: hsup.2 | exists (point 0)].
Qed.

Variables (Q : C 0) (hQ : rep 0 Q).
Hypothesis hRadon :
  is_radon_measure (normal_top_image (normal_top_variation Q)).

(** Source for [normal_top_gauge]: the gauge
    M(f) = sup f ||Q|| p^{-1}(spt f) for f in K(R^n)^+, Federer 4.5.8,
    p. 482 (bound for T, with mu[p^{-1}(K)] < oo, p. 481).
    Definition. *)
Definition normal_top_gauge (f : VT -> R) : R :=
  sup (range f) *
  fine (normal_top_variation Q (normal_top_cylinder (real_function_support f))).

(** Source for [normal_top_gauge_monotone]: M is monotone on K(R^n)^+,
    Federer 4.5.8, p. 482, as required by 4.1.5, p. 350.  Supplied
    proof detail. *)
Lemma normal_top_gauge_monotone f g :
  Kplus f -> Kplus g -> function_le f g ->
  normal_top_gauge f <= normal_top_gauge g.
Proof.
move=> hf hg hfg.
have [hsf hf0] := normal_top_kplus_sup hf.
have [hsg hg0] := normal_top_kplus_sup hg.
have hsup : sup (range f) <= sup (range g).
  have hdown : range f `<=` down (range g).
    move=> _ [v _ <-]; apply/downP.
    by exists (g v); [exists v | exact: hfg].
  exact: sup_le hdown hsf.1 hsg.
have hspt : real_function_support f `<=` real_function_support g.
  apply: closureS => v hv hgv; apply: hv; apply/eqP.
  by rewrite eq_le (hf.2 v) andbT -hgv; exact: hfg.
have hm : is_measure (normal_top_variation Q).
  rewrite (normal_top_variation_represented hQ).
  exact: (distribution_representation_measure
    (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 (n + 1) 0 setT hU Q hQ))).
have [_ hfin] := normal_top_cylinder_finite hRadon hg.1.2.
have hcyl : normal_top_cylinder (real_function_support f) `<=`
    normal_top_cylinder (real_function_support g).
  by move=> x [v hv hvx]; exists v => //; exact: hspt.
have hle := measure_mono hm hcyl.
have hfinf := le_lt_trans hle hfin.
apply: ler_pM => //; first exact: fine_ge0 (measure_nonnegative hm _).
apply: fine_le => //; rewrite ge0_fin_numE //; exact: measure_nonnegative.
Qed.

End NormalTopGauge.

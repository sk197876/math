(** Federer (1969), 4.5.8, p. 481, with 4.3.1, p. 437 ("spt <T,f,y>
    is contained in f^{-1}{y} /\ spt T"): for S in N_n^loc(R^{n+1})
    and L^n almost all y, the support of the local slice <S,p,y> lies
    in the fibre p^{-1}{y}; hence ||<S,p,y>|| vanishes off the fibre
    (4.1.7, pp. 358-359).  Supplied proof detail of "gamma(x) =
    <S,p,x>(Y_{n+1})". *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed NormalCurrentsUP
  FlatCurrentsUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  EuclideanLebesgueDimensions LipschitzUP SmoothCompactSet SmoothTestSpaces
  SmoothTestEvaluation CurrentSupportGeometry CurrentTestFormProduct
  CurrentContraction CurrentScalarCutoffs CurrentSupportAgreement
  CurrentSupportLinearUnion CurrentRadonSupport
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MapSliceDefinition
  MapSliceSliceLaws MapSliceLocalFlat
  NormalTopSlab NormalTopSlabForm NormalTopSliceBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopSliceSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DT d := (@current_test_space R h2 (n + 1) setT hU d).
Local Notation hE d := (@current_smooth_space_laws R h2 (n + 1) setT hU d).
Local Notation inc d := (smooth_test_inclusion (hE d)).
Local Notation contract0 d beta T :=
  (@current_contraction R h2 (n + 1) 0 d setT hU (inc 0 beta) T).
Local Notation support m := (@current_support R h2 (n + 1) setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation var m P hP :=
  (@NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation p := (@normal_top_projection R n).
Local Notation hp := (@normal_top_projection_lipschitz R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

Variables (S : C n) (hS : lnormal S).
Local Notation hL := (normal_top_locally_flat hS).
Local Notation Zy y := (normal_top_slice hL y).

(** Source for [normal_top_slice_support]: "spt <T,f,y> is contained in
    f^{-1}{y} /\ spt T", Federer 4.3.1, p. 437, for the local slice
    <S,p,y> of 4.5.8, p. 481, and L^n almost all y.  Supporting lemma;
    proof detail supplied: near a point x of spt <S,p,y> choose a
    cutoff gamma in D^0 equal to 1 on an open W containing x; then
    <S,p,y> and <S,p,y> restricted gamma = <S restricted gamma,p,y>
    agree on tests supported in W (4.1.1, p. 345), so x lies in the
    support of the latter, which is in p^{-1}{y}. *)
Lemma normal_top_slice_support :
  measure_almost_everywhere Leb
    [set y | forall x, support 0 (Zy y) x -> p x = y].
Proof.
apply: (measure_almost_everywhere_mono hLeb _
  (@federer_4_3_1_slice_locally_flat R h2 (n + 1) n 0 setT hU p hp S hL))
  => y [hy _] x hx.
pose K := @Build_smooth_compact_set R X NX hNX setT [set x]
  (fun z _ => I) (@compact_set1 XT x).
have [gamma [W [hWo [hKW [_ hOne]]]]] :=
  @current_compact_scalar_cutoff R h2 (n + 1) setT hU K.
pose Z' := contract0 0 gamma (Zy y).
have hAgree : forall psi : DT 0,
    @current_test_support R h2 (n + 1) 0 setT hU psi `<=` W ->
    @current_value R h2 (n + 1) setT hU 0 (Zy y) psi =
    @current_value R h2 (n + 1) setT hU 0 Z' psi.
  move=> psi hpsi; rewrite /Z' current_contraction_evaluation.
  by rewrite (@map_slice_cutoff_test_fix R h2 (n + 1) setT hU 0 gamma W psi
    hOne hpsi).
have hDiff := @current_support_difference_agreement R h2 (n + 1) 0 setT hU
  (Zy y) Z' W hWo hAgree.
have hxW : W x by apply: hKW.
have hSplit : Zy y = 1 *: Z' + (Zy y - Z') by rewrite scale1r addrC subrK.
have hU' := @current_support_linear_union R h2 (n + 1) 0 setT hU 1 Z'
  (Zy y - Z').
rewrite hSplit in hx; have [hxZ|hxD] := hU' x hx; last first.
  by have [_ hn] := hDiff x hxD; exfalso; exact: hn.
have hSupp := @federer_4_3_1_slice_support R h2 (n + 1) n setT hU p hp 0
  (contract0 n gamma S) (hL gamma) y Z' (hy gamma).
by have [hf _] := hSupp x hxZ.
Qed.

(** Source for [normal_top_slice_fibre_null]: ||<S,p,y>|| vanishes off
    p^{-1}{y} for L^n almost all y, Federer 4.3.1, p. 437, with the
    support theorem of 4.1.7, pp. 358-359, as used for "gamma(x) =
    <S,p,x>(Y_{n+1})" in 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_slice_fibre_null :
  measure_almost_everywhere Leb [set y | forall hR : rep 0 (Zy y),
    var 0 (Zy y) hR [set x : UT | p (set_val x) <> y] = 0%E].
Proof.
apply: (measure_almost_everywhere_mono hLeb _ normal_top_slice_support)
  => y hy hR.
have hN := @current_radon_outside_support_null R h2 (n + 1) 0 setT hU
  (Zy y) hR.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 (n + 1) 0 setT hU (Zy y) hR)).
apply: (measure_null_subset hm _ hN) => x hx hsx.
exact: hx (hy _ hsx).
Qed.

End NormalTopSliceSupport.

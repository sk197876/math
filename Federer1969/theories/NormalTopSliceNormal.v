(** Federer (1969), 4.5.8, p. 481, with 4.3.1, p. 437, and 4.3.2 (3),
    p. 438: the slices <S,p,y> of S in N_n^loc(R^{n+1}).
    For L^n almost all y: <S,p,y> restricted beta = <S restricted
    beta,p,y> for every beta in D^0(R^{n+1}); <S restricted beta,p,y>
    is normal for a fixed beta (4.3.2 (3)); hence <S,p,y> is
    representable by integration (4.1.7, p. 358, through the local
    criterion of 4.1.5). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  AlternatingForms AlternatingZero ExteriorGrading CurrentCoefficientNorms
  MultivectorDualUP
  MultivectorDualSealed CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalCurrentsUP FlatCurrentsUP
  LocallyNormalScalarContraction CurrentNormalOriginalFlat MeasureUP
  MeasureAlmostUP MeasureAlmostBasic EuclideanLebesgueDimensions LipschitzUP
  LipschitzConstantSealed OpenLocalLipschitzCompact SmoothCompactSet
  SmoothCompactExhaustionUP SmoothCompactExhaustionExistence SmoothTestSpaces
  SmoothTestEvaluation CurrentSupportGeometry CurrentTestFormProduct
  CurrentContraction CurrentScalarCutoffs CurrentLocalRepresentation
  CurrentRepresentableSmoothProducts MapSliceDefinition MapSliceSliceLaws
  MapSliceLocalFlat SlicePropertiesNormal NormalTopSlab NormalTopSlabForm
  NormalTopSliceBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopSliceNormal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DT d := (@current_test_space R h2 (n + 1) setT hU d).
Local Notation hE d := (@current_smooth_space_laws R h2 (n + 1) setT hU d).
Local Notation inc d := (smooth_test_inclusion (hE d)).
Local Notation contract0 d beta T :=
  (@current_contraction R h2 (n + 1) 0 d setT hU (inc 0 beta) T).
Local Notation tsupport d := (@current_test_support R h2 (n + 1) d setT hU).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation p := (@normal_top_projection R n).
Local Notation hp := (@normal_top_projection_lipschitz R n).
Local Notation slice T hT y :=
  (@map_slice R h2 (n + 1) n 0 setT hU p hp T hT y).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

Variables (S : C n) (hS : lnormal S).
Local Notation hL := (normal_top_locally_flat hS).
Local Notation Zy y := (normal_top_slice hL y).

(** Source for [normal_top_slice_contraction]: "<R,f,y> restricted
    beta = <R restricted beta,f,y> for all beta in D^0(U)", Federer
    4.3.1, p. 437, for R = S and f = p of 4.5.8, p. 481, for L^n almost
    all y.  Supporting lemma. *)
Lemma normal_top_slice_contraction :
  measure_almost_everywhere Leb [set y | forall beta : DT 0,
    contract0 0 beta (Zy y) = slice (contract0 n beta S) (hL beta) y].
Proof.
apply: (measure_almost_everywhere_mono hLeb _
  (@federer_4_3_1_slice_locally_flat R h2 (n + 1) n 0 setT hU p hp S hL))
  => y [hy _] beta.
apply/esym/(@map_slice_at_eq R h2 (n + 1) n 0 setT hU p hp).
exact: hy beta.
Qed.

(** Source for [normal_top_cutoff_slice_normal]: "(3) If T in
    N_(m,K)(U), then <T,f,y> in N_(m-n,K)(U) for L^n almost all y",
    Federer 4.3.2 (3), p. 438, for T = S restricted beta, which is
    normal (4.1.7, p. 358), with K its support.  Supporting lemma. *)
Lemma normal_top_cutoff_slice_normal (beta : DT 0) :
  measure_almost_everywhere Leb [set y | @is_normal_current R h2 (n + 1)
    setT hU 0 (slice (contract0 n beta S) (hL beta) y)].
Proof.
have hW := locally_normal_compact_scalar_contraction beta hS.
pose K := @Build_smooth_compact_set R X NX hNX setT
  (@current_support R h2 (n + 1) setT hU n (contract0 n beta S))
  (fun x _ => I) hW.2.
have hNK : @normal_currents_supported_in R h2 (n + 1) setT hU n K
  (contract0 n beta S) by split.
have hLip := @norm_open_local_lipschitz_compact R X (R_n R n) NX NZ hNX hNZ
  setT p (smooth_compact_carrier K) hU hp (smooth_compact_is_compact K)
  (smooth_compact_in_domain K).
have hAE := @federer_4_3_2_3 R h2 (n + 1) n setT hU p hp K _
  (LipschitzConstant.laws hLip) 0 (contract0 n beta S) (hL beta) hNK.
apply: (measure_almost_everywhere_mono hLeb _ hAE) => y [_ [hN _]].
exact: hN.
Qed.

(** Source for [normal_top_slice_represented]: <S,p,y> is representable
    by integration for L^n almost all y, as used for "<S,p,x>(Y_{n+1})"
    in Federer 4.5.8, p. 481.  Supporting lemma; proof detail
    supplied: with cutoffs beta_i equal to 1 near a compact exhaustion
    K_i, <S,p,y> restricted gamma = <S restricted beta_i,p,y>
    restricted gamma for spt gamma in K_i, and the right side is
    representable (4.3.2 (3), 4.1.7); the local criterion of 4.1.5
    (current_compact_scalar_representation) applies. *)
Lemma normal_top_slice_represented :
  measure_almost_everywhere Leb [set y | rep 0 (Zy y)].
Proof.
have [Kx hKx] := @smooth_compact_exhaustion_exists R X NX hNX (n + 1)
  (@coordinate_basis R (n + 1)) (@coordinate_basisP R (n + 1)) setT hU.
have hCut : forall i : nat, exists gW : DT 0 * set X,
    smooth_compact_carrier (Kx i) `<=` gW.2 /\
    forall x, gW.2 x -> @current_test_value R h2 (n + 1) setT hU 0 gW.1 x =
      @zero_form R X R^o 1.
  move=> i; have [gamma [W [_ [hKW [_ hOne]]]]] :=
    @current_compact_scalar_cutoff R h2 (n + 1) setT hU (Kx i).
  by exists (gamma, W).
have [g hg] := choice hCut.
have hAE := measure_almost_everywhere_countable hLeb (countableP _)
  (fun i (_ : [set: nat] i) => normal_top_cutoff_slice_normal (g i).1).
have hAll := measure_almost_everywhere_and hLeb hAE
  normal_top_slice_contraction.
apply: (measure_almost_everywhere_mono hLeb _ hAll) => y [hN hC].
apply: current_compact_scalar_representation => delta.
have [K hK] := smooth_test_support_bound (hE 0) delta.
have [i [V [_ [hKV hVK]]]] := smooth_compact_exhaustion_neighbourhood hKx K.
have hSub : tsupport 0 delta `<=` (g i).2.
  by move=> x hx; apply: (hg i).1; apply: hVK; apply: hKV; apply: hK.
rewrite -(@map_slice_cutoff_contraction R h2 (n + 1) setT hU 0 (g i).1 delta
  (g i).2 (Zy y) (hg i).2 hSub) hC.
apply: current_contraction_represented.
exact: (hN i I).1.1.
Qed.

End NormalTopSliceNormal.

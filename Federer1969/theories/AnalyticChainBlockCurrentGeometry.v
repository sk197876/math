(** Federer (1969), 4.2.28, p. 433. Dimension and finite
    Hausdorff mass for the carriers of an oriented block
    current and its boundary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates FiniteDualDimension SetGermUP SetGermSealed
  SetGermOrder SetGermBooleanOrder SetGermBoundary
  AnalyticIdealDepthMonotonicity AnalyticSetLocalDepth
  AnalyticGermRing GermVanishingSealed AnalyticDepthSealed
  IdealVarietyGermSealed InnerOwnNormTopology HausdorffMeasure
  CompactLocalFiniteMass AnalyticChainOrientationField
  AnalyticChainBlockEquations AnalyticChainBlockGerm
  AnalyticChainBlockTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainBlockCurrentGeometry.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation NT := (real_norm_metric_space hNX).
Local Notation XT := (Topological.clone NT _).
Local Notation IT := (inner_metric_space hB).
Local Notation e := (@coordinate_basis R n).
Local Notation he := (@coordinate_basisP R n).
Local Notation ideal := (@AnalyticSetIdeal.value R X NX hNX 0).
Local Notation depth := (@AnalyticDepth.value R X ip hB n e he (dual_basis he)).
Local Notation dimG x := (depth (ideal x)).
Local Notation dimAt := (@analytic_set_local_depth R n).
Local Notation hull hI := (@IdealVarietyGerm.value R X NX hNX 0 _ hI).
Local Notation germ := (@set_germ XT 0).
Local Notation meet := (@SetGerms.meet XT 0).
Local Notation shift := (@analytic_block_translate_set R n).

(** Source for [analytic_block_local_depth_mono]: the germ
    dimension comparison used in Federer 4.2.28, p. 433 for
    supports lying in the original analytic block carriers. *)
Lemma analytic_block_local_depth_mono (A B : set X) a :
  A `<=` B -> (dimAt A a <= dimAt B a)%N.
Proof.
move=> hAB.
apply: (@analytic_variety_ideal_depth_monotone R X ip hB n e he
  (dual_basis he)).
apply: set_germ_subset_from_sets => x hx.
exact: hAB (a + x) hx.
Qed.

(** Source for [analytic_block_local_depths]: the full carrier
    and boundary carrier of a block in Federer 4.2.28, p. 433
    have the required dimensions at the points in U where the
    respective carrier is present. *)
Lemma analytic_block_local_depths m (U S : set X) (b : X)
    (f : 'I_(n - m) -> X -> R) (g : X -> R) (a : X) :
  @is_functional_analytic_presentation R n m U S f g -> S b -> U a ->
  let B := @connected_component XT S b in
  let C := @closure XT B in
  C a -> (dimAt C a <= m)%N /\
    (~ B a -> (dimAt (U `&` (C `\` B)) a < m)%N).
Proof.
move=> hP hb ha B C haC.
have [hI [hV hCV hD hCut _]] :=
  @analytic_block_local_germ_data R n m U S b f g a hP hb ha haC.
pose v := hull hI.
pose Z := @analytic_block_cutoff_variety R n U g.
pose w := germ (shift a Z).
pose K := U `&` (C `\` B).
have hDepthMono beta gamma : set_germ_subset beta gamma ->
    (dimG beta <= dimG gamma)%N :=
  @analytic_variety_ideal_depth_monotone R X ip hB n e he (dual_basis he)
    beta gamma.
split.
- exact: (leq_trans (hDepthMono _ _ hCV) hD).
move=> hNotB.
have [_ _ _ hKZ] := @analytic_block_equation_data R n m U S b f g hP hb.
have hKC : set_germ_subset (germ (shift a K)) (germ (shift a C)).
  apply: set_germ_subset_from_sets => x hx.
  exact: hx.2.1.
have hKW : set_germ_subset (germ (shift a K)) w.
  apply: set_germ_subset_from_sets => x hx.
  exact: hKZ (a + x) hx.
have hKV := set_germ_subset_transitive hKC hCV.
have hKCut : set_germ_subset (germ (shift a K)) (meet v w).
  exact: set_germ_subset_meet_bound hKV hKW.
case: hCut => hCut.
- have haK : K a := conj ha (conj haC hNotB).
  exfalso; apply: (@analytic_set_translated_nonempty R n K a haK).
  apply: set_germ_subset_empty.
  by rewrite -hCut.
exact: (leq_ltn_trans (hDepthMono _ _ hKCut) hCut).
Qed.

(** Source for [analytic_block_compact_hausdorff_finite]: when
    the closure is compact in U, the local Hausdorff estimates
    on p. 433 of Federer 4.2.28 yield finite mass on the whole block. *)
Lemma analytic_block_compact_hausdorff_finite m (U S : set X) (b : X)
    (f : 'I_(n - m) -> X -> R) (g : X -> R) :
  @is_functional_analytic_presentation R n m U S f g -> S b ->
  let B := @connected_component XT S b in
  let C := @closure XT B in
  @compact XT C -> C `<=` U -> (@hausdorff_measure R NT m B < +oo)%E.
Proof.
move=> hP hb B C hC hCU.
have hFinite := @compact_local_finite_mass R XT
  (@hausdorff_measure R NT m) B C (@hausdorff_measure_is_measure R NT m) hC.
have hBC : B `<=` C := @subset_closure XT B.
have hLocal a : C a -> exists Q : set X, @open XT Q /\ Q a /\
    (@hausdorff_measure R NT m (B `&` Q) < +oo)%E.
  move=> haC.
  have [hI [_ _ _ _ [Q [hQ [haQ hMass]]]]] :=
    @analytic_block_local_germ_data R n m U S b f g a hP hb (hCU a haC) haC.
  exists Q; split; first exact hQ.
  split; first exact haQ.
  by rewrite inner_own_norm_hausdorff.
have hMass := hFinite hLocal.
by rewrite (setIidl hBC) in hMass.
Qed.
End AnalyticChainBlockCurrentGeometry.

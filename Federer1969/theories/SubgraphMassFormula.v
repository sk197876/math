(** Federer (1969), 4.5.9 (1), pp. 482 and 486. The subgraph boundary
    has the Hausdorff variation of its graph, equivalently the image of
    Lebesgue measure with the graph Jacobian as density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormBoundedLinearTopology InnerNorm InnerMetric
  InnerOwnNormTopology GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness LipschitzUP MetricLocalLipschitzContinuity
  CurrentSpaces CurrentIntegrationCriterion CurrentAmbientVariation
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  HausdorffMeasure HausdorffClosedCoverAgreement EuclideanLebesgueDimensions
  EuclideanJacobianMeasurable JacobianDensityMeasure MeasureUP
  MeasureRestriction MeasureDensity MeasurePushforward
  MeasureContinuityBelow RegularMeasureContinuity BorelRegularMeasureUP
  RadonMeasureUP RadonBorelRegularity TopologicalBorel ExtendedRealOrderLimit
  ExtendedIncreasingLimitSupremum NormalTopSlabForm SubgraphCurrentBoundary
  SubgraphGraphMap SubgraphLipschitzModification SubgraphShearLipschitz
  SubgraphPushforwardImage SubgraphMassLocal SubgraphMassAreaMeasure
  SubgraphMassJacobian.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphMassFormula.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation EX := (real_norm_metric_space hNX).
Local Notation IX :=
  (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation rep :=
  (@is_integration_representable_current R h2 (n + 1) n setT hU).
Local Notation H := (@hausdorff_measure R IX n).
Local Notation W r := ([set y : EX | NX y < r]).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation amb T hT :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) n setT hU T hT).
Local Notation g := (subgraph_graph_map f).
Local Notation gt r :=
  (subgraph_graph_map (subgraph_lipschitz_modification f r)).
Local Notation J := (euclidean_jacobian_measure g).

(** Source for [subgraph_graph_area_on_ball]: Federer 4.5.9 (1), proof
    on p. 486, applies 3.2.3 to the univalent graph. The original graph
    and its globally Lipschitz modification give the same graph image
    and Jacobian measure inside the ball (supplied proof detail). *)
Lemma subgraph_graph_area_on_ball (r : R) (hr : 0 < r) (B : set EX) :
  H (g @` setT `&` (W r `&` B)) = measure_pushforward g J (W r `&` B).
Proof.
pose A := g @^-1` (W r `&` B).
have hA x : A x -> NZ x < r.
  by move=> hx; exact: le_lt_trans (subgraph_graph_norm_ge f x) hx.1.
have eG : gt r @` A = g @` setT `&` (W r `&` B).
  apply/seteqP; split.
    move=> _ [x hx <-].
    rewrite (subgraph_graph_modification_agree f (hA x hx)).
    by split=> //; exists x.
  move=> _ [[x _ <-] hx]; exists x => //.
  by rewrite (subgraph_graph_modification_agree f (hA x hx)).
rewrite -eG (subgraph_mass_area_measure hLip hr).
change (euclidean_jacobian_measure (gt r) A = J A).
exact: (@subgraph_jacobian_measure_agreement R n f hLip r A hA).
Qed.

(** Source for [federer_4_5_9_1_mass]: the mass conclusion of Federer
    4.5.9 (1), p. 482, with the Hausdorff identity in its proof, p. 486.
    The variation of S equals H^n restricted to im g and equals the
    image under g of L^n with density J_n g. The equalities concern
    every target set. Exhaustion by open balls uses 2.1.3(4) and
    2.1.5(1), pp. 55–57 (supplied proof detail). *)
Theorem federer_4_5_9_1_mass (hS : rep S) :
  amb S hS = measure_restrict H (g @` setT) /\
  amb S hS = measure_pushforward g J.
Proof.
pose V k := W (k.+1%:R).
have hInc j k : (j <= k)%N -> V j `<=` V k.
  move=> hjk y hy; apply: lt_le_trans hy _.
  by rewrite ler_nat ltnS.
have hCover y : exists k, V k y.
  have h0 : 0 <= NX y by exact: inner_norm_nonnegative.
  exists (Num.bound (NX y)); apply: lt_le_trans (archi_boundP h0) _.
  by rewrite ler_nat.
have hRadon : is_radon_measure (amb S hS).
  rewrite current_open_ambient_variation_actual.
  move: (S) hS => P hP.
  have eU : hU = (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
    exact: Prop_irrelevance.
  move: P hP; rewrite eU => P hP.
  exact: (current_ambient_variation_laws hP).2.
have hm := current_open_ambient_variation_measure hS.
have hreg := borel_regular_is_regular hm (radon_borel_regular hm hRadon).
have hH := @hausdorff_measure_is_measure R IX n.
have hHreg := borel_regular_is_regular hH
  (@hausdorff_measure_borel_regular R IX n).
have hG : continuous (g : EZ -> EX).
  exact: metric_local_lipschitz_continuous_whole
    (federer_4_5_9_1_lipschitz hLip).
have hJmeas k : measure_measurable J (g @^-1` V k).
  have hVo : open (V k).
    rewrite openE => y hy.
    apply/(@norm_domain_interior_neighbourhood R X NX hNX (V k) y).
    have eV : V k = (fun z => NX (z - 0) < k.+1%:R).
      by apply: funext => z; rewrite subr0.
    move: hy; rewrite eV; exact: (@norm_open_ball_domain_interior R X NX hNX
      0 k.+1%:R y).
  have hPre := (@continuousP EZ EX g).1 hG _ hVo.
  apply: (measure_with_density_measurable (euclidean_lebesgue_is_measure R n)
    (subgraph_jacobian_nonnegative_almost hLip)).
  apply: (borel_regular_borel_measurable (euclidean_lebesgue_is_measure R n)
    (euclidean_lebesgue_borel_regular R n)).
  exact: (inner_own_norm_borel_iff (@euclidean_inner_productP R n) _).2
    (open_borel_set hPre).
have eValues B : amb S hS B = H (g @` setT `&` B) /\
    amb S hS B = measure_pushforward g J B.
  have eUnion E : (\bigcup_k (V k `&` E)) = E.
    apply/seteqP; split=> [y [k _ [_ hy]]//|y hy].
    by have [k hk] := hCover y; exists k.
  have hBV j k : (j <= k)%N -> (V j `&` B) `<=` (V k `&` B).
    by move=> hjk y [hyV hyB]; split=> //; exact: hInc j k hjk y hyV.
  have hlim := regular_measure_continuity_below hm hreg hBV.
  rewrite eUnion in hlim.
  have eLoc k : amb S hS (V k `&` B) = H (g @` setT `&` (V k `&` B)).
    apply: (subgraph_graph_local_variation hLip hS).
    by rewrite ltr0n.
  split.
    have hlimH := regular_measure_continuity_below hH hHreg
      (A := fun k => V k `&` (g @` setT `&` B))
      (fun j k hjk y hy => conj (hInc j k hjk y hy.1) hy.2).
    rewrite eUnion in hlimH.
    apply: (extended_order_limit_unique hlim.2).
    have -> : (fun k => amb S hS (V k `&` B)) =
        (fun k => H (V k `&` (g @` setT `&` B))).
      by apply: funext => k; rewrite eLoc setICA.
    exact: hlimH.2.
  pose F k := g @^-1` V k.
  have hFm j k : (j <= k)%N -> F j `<=` F k.
    by move=> hjk x hx; exact: hInc j k hjk (g x) hx.
  have eF : (\bigcup_k F k) = @setT Z.
    apply/seteqP; split=> // x _.
    by have [k hk] := hCover (g x); exists k.
  pose J' := measure_restrict J (g @^-1` B).
  have hm' : is_measure J'.
    exact: measure_restrict_is_measure
      (subgraph_jacobian_measure_is_measure hLip) _.
  have hFJ k : measure_measurable J' (F k).
    exact: measure_restrict_measurable (hJmeas k).
  have hlimJ := measure_continuity_below hm' hFJ hFm.
  rewrite eF /J' /measure_restrict setIT in hlimJ.
  apply: (extended_order_limit_unique hlim.2).
  have -> : (fun k => amb S hS (V k `&` B)) =
      (fun k => J (g @^-1` B `&` F k)).
    apply: funext => k; rewrite eLoc.
    rewrite (subgraph_graph_area_on_ball (r := k.+1%:R));
      last by rewrite ltr0n.
    by rewrite /measure_pushforward /F preimage_setI setIC.
  exact: hlimJ.2.
split; apply: funext => B; [exact: (eValues B).1|exact: (eValues B).2].
Qed.

End SubgraphMassFormula.

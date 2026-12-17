(** Federer (1969), 4.3.11, p. 449, in the coordinates of the quoted
    special case. Apply the top-dimensional constancy step of 4.1.31(2),
    pp. 389–390, and 4.1.26, pp. 383–384, before restricting the
    density to a particular level. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  MetricClosedBalls FiniteCoordinates ExteriorGrading FiniteExteriorPowers
  MeasureUP MeasureBasic MeasureAlmostUP
  EuclideanLebesgueDimensions EuclideanNoncenteredVitali EuclideanNormCountableBase
  NormOpenComponents CurrentSpaces CurrentDensityUP CurrentDensityAction TopCurrentAllDegreeConstancy
  TopDensityOpenAlmostConstancy SliceTransverseDensityRepresentative
  BorelFunctionUP RealMetricBackground.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateTopDensity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XN := (real_norm_metric_space hN).
Local Notation XI := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (euclidean_lebesgue_is_measure R m).

(** Source for [slice_transverse_euclidean_open_positive]: the ball
    normalization in 2.7.16, p. 135, applied inside a nonempty open set. *)
Lemma slice_transverse_euclidean_open_positive (W : set XN) x :
  open W -> W x -> (0 < Leb W)%E.
Proof.
move=> hW hx.
have [e he hBall] := proj1 (metricType_numDomainType.nbhs_mdistP x W)
  (open_nbhs_nbhs (conj hW hx)).
have he2 : 0 < e/2 by rewrite divr_gt0 // ltr0n.
have hHalf : e/2 < e by rewrite ltr_pdivrMr ?ltr0n // mulr_natr ltrDl.
pose B := @metric_closed_ball R [the metricType R of XI] x (e/2).
have hSub : B `<=` W.
  move=> y hy; apply: hBall.
  change (is_true ((mdist (x:XI) (y:XI) <= e/2)%R)) in hy.
  change (is_true (mdist (x:XN) (y:XN)<e)).
  rewrite real_norm_metric_distanceE -(@inner_metric_distanceE R X _ _ (x:XI) (y:XI)).
  exact: le_lt_trans hy hHalf.
exact: (lt_le_trans (euclidean_closed_ball_positive (x:XI) he2)
  (@measure_mono R X Leb hLeb B W hSub)).
Qed.

Local Notation top := (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Variables (T : @full_current_space R h2 m m) (r : X -> R).
Hypothesis hField : @is_locally_integrable_current_density R h2 m m Leb
  (fun x => r x*:top).
Hypothesis hAction : @is_current_density_action R h2 m m Leb
  (fun x => r x*:top) T.
Variables (B : set X) (M : R).
Hypotheses (hClosed : @closed XN B) (hBoundary : @top_current_boundary_carried R h2 m T B).
Hypothesis hM : 0 <= M.
Hypothesis hBound : measure_almost_everywhere_on Leb (~` B) [set x | `|r x| <= M].

(** Source for [slice_transverse_top_density]: the coefficient on
    the complement of the boundary graphs in Federer 4.3.11, p. 449.
    The value zero on the closed excluded set is convenient for its
    null intersection with the transverse fibre. *)
Theorem slice_transverse_top_density :
  exists g : X -> R,
    is_borel_function (fun x : XN => (g x : real_line_metric R)) /\
    measure_almost_everywhere_on Leb (~` B) [set x | r x = g x] /\
    (forall x, B x -> g x = 0) /\
    (forall x, `|g x| <= M) /\
    (forall x, ~B x -> exists W : set XN, open W /\ W x /\ W `<=` (~` B) /\
      forall y, W y -> g y = g x).
Proof.
have [C hC] := @euclidean_norm_countable_open_base R m.
have hOpen : @open XN (~` B) := closed_openC hClosed.
have hLocal (x:XN) : ~B x -> exists (W:set XN) (c:R),
    open W /\ W x /\ W `<=` (~` B) /\
    measure_almost_everywhere_on Leb W [set y | r y = c].
  move=> hx.
  pose W := @connected_component XN (~` B) x.
  have hW : open W := @norm_open_components_open R X N hN (~` B) x hOpen.
  have [c hc] := @top_current_all_degree_component_constancy R h2 m T B hClosed hBoundary x hx.
  exists W,c; split=> //; split; first exact: connected_component_refl hx.
  split; first exact: (@connected_component_sub XN (~` B) x).
  exact: (@top_density_open_almost_constant R h2 m r hField T hAction W hW c hc).
have [g [hBorel [hAgree [hOutside [hBounded hLoc]]]]] :=
  @slice_transverse_density_representative R [the topologicalType of XN] Leb hLeb
    slice_transverse_euclidean_open_positive C hC r (~` B) M hOpen hM hBound hLocal.
exists g; split=> //; split=> //; split=> // x hx.
exact: (hOutside x (fun hn => hn hx)).
Qed.
End CoordinateTopDensity.

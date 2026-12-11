(** Federer (1969), 5.2.3, pp. 536–537: the local
    gradient estimate for the original weak solution and
    shifted coercivity on smooth tests. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  EuclideanClosedBallCompact EuclideanNormClosedBalls EuclideanDistributionMeasureContext
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness NormRegularity
  CurrentMapDifferential MeasureUP MeasureRestriction RestrictedFunctionMeasurability
  PartialFunctionUP PartialFunctionBasic CoveringFamilyUP MetricClosedBalls
  BorelRegularMeasureUP SymmetricForms SymmetricOperatorNorm EllipticL2
  EllipticWeakSystems EllipticTestGradient EllipticCompactL2Norm EllipticLocalMeasurability
  EllipticCoefficientContinuity EllipticWeakRestrictedData EllipticWeakRegularization
  EllipticShiftedRegularization EllipticWeakBallEstimate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WeakEstimate.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation J := (@euclidean_inner_product R k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NR := (fun z : R^o => (`|z|)%R).
Variable U : set X.
Local Notation S := [set x : T | U x].
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation nu := (measure_restrict mu S).
Local Notation D := (@current_map_differential R m k U).
Variable A : X -> S_m H R^o 2.
Variables lambda c M : R.
Variables (Omega : partial_function T TH) (chi : partial_function T TY).
Variable f : X -> Y.
Local Notation tY := (fun g : X -> Y => partial_function_total (fun x : T => (g x : TY))).
Local Notation tH := (fun g : X -> H => partial_function_total (fun x : T => (g x : TH))).
Variable b : T.
Variables r rho : R.
Local Notation Br := (metric_open_ball b r).
Local Notation BR := (metric_open_ball b rho).
Local Notation Fnorm := (elliptic_ball_l2_norm b rho (tY f)).
Local Notation Gnorm := (elliptic_ball_l2_norm b r (tH (D f))).
Local Notation Onorm := (elliptic_ball_l2_norm b rho Omega).
Local Notation Xnorm := (elliptic_ball_l2_norm b rho chi).
Hypothesis hU : @open NT U.
Hypotheses (hc : 0<=c) (hcM : c<=M).
Hypothesis hBound : forall x, U x -> (symmetric_operator_norm GH.1 NR (A x) <= M%:E)%E.
Hypothesis hA : is_elliptic_coefficient_continuous NX GH U A.
Hypothesis hSol : is_elliptic_weak_solution U A lambda Omega chi f.
Hypothesis hShift : is_elliptic_shifted_coercivity U A lambda c.
Hypotheses (hr : 0<r) (hrR : r<rho) (hBR : BR `<=` S).

(** Source for [elliptic_weak_solution_finite_ball_estimate]:
    the final display in Federer 5.2.3, p. 536, when the
    four local norm values are finite. *)
Theorem elliptic_weak_solution_finite_ball_estimate (a p om ch : R) :
  Gnorm=a%:E -> Fnorm=p%:E -> Onorm=om%:E -> Xnorm=ch%:E ->
  c * a <= om + (rho-r) * ch + Num.sqrt c * Num.sqrt M * p / (rho-r).
Proof.
move=> hGa hFa hOmega hChi.
have hM := le_trans hc hcM.
pose hn := measure_restrict_is_measure (euclidean_lebesgue_is_measure R m) S.
have [hOm _] := @elliptic_lp2_hilbert_data R T H Q hH nu hn Omega hSol.2.1.
have [hCh _] := @elliptic_lp2_hilbert_data R T Y J hY nu hn chi hSol.2.2.1.
have hClass := @elliptic_weak_system_class_one_regularization R m k U A lambda M Omega chi f
  hM hBound hA hSol.
have hCoer := @elliptic_shifted_coercivity_class_one_regularization R m k U A lambda c M
  hU hM hBound hA hShift.
exact: (@elliptic_weak_ball_gradient_estimate R m k U A lambda c M Omega chi f b r rho a p om ch
  hU hc hcM hBound hSol.1 hOm hCh hClass hCoer hr hrR hBR hGa hFa hOmega hChi).
Qed.

(** Source for [elliptic_weak_solution_ball_estimate]: the
    same estimate of Federer 5.2.3, pp. 536–537, in the
    original L² norm convention when the outer norm of f
    is possibly infinite. *)
Theorem elliptic_weak_solution_ball_estimate :
  (Gnorm < +oo /\ c%:E*Gnorm <= Onorm+(rho-r)%:E*Xnorm+
      (((Num.sqrt c * Num.sqrt M) / (rho-r))%R)%:E * Fnorm)%E.
Proof.
pose hm := euclidean_lebesgue_is_measure R m.
pose hn := measure_restrict_is_measure hm S.
pose hbr := measure_restrict_is_measure hm BR.
have hGap : 0<rho-r by rewrite subr_gt0.
have [hOm [lOm [hOmN _]]] := @elliptic_lp2_hilbert_data R T H Q hH nu hn Omega hSol.2.1.
have [hCh [lCh [hChN _]]] := @elliptic_lp2_hilbert_data R T Y J hY nu hn chi hSol.2.2.1.
have hBRm : measure_measurable mu BR :=
  borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m) (@metric_open_ball_open R T b rho).
have hBRn := measure_restrict_measurable S hBRm.
have [om [hom [hom0 _]]] := @elliptic_l2_restriction_finite R T H Q hH nu hn Omega BR lOm hBRn hOm hOmN.
have [ch [hch [hch0 _]]] := @elliptic_l2_restriction_finite R T Y J hY nu hn chi BR lCh hBRn hCh hChN.
rewrite (@elliptic_l2_nested_restriction R T H Q hH mu Omega S BR hBR) in hom.
rewrite (@elliptic_l2_nested_restriction R T Y J hY mu chi S BR hBR) in hch.
pose K := @metric_closed_ball R NT b r.
have hK : @compact NT K := @euclidean_norm_closed_ball_compact R m b r.
have hDist t : metric_open_ball b t=[set x : T | NX (x-b)<t].
  apply: funext=> x; apply: propext.
  change ((mdist b x<t) <-> (NX (x-b)<t)).
  by rewrite inner_metric_distanceE -opprB inner_normN.
have hKU : K `<=` U.
  move=> x hx; apply: (@hBR x).
  rewrite hDist; apply: le_lt_trans _ hrR.
  by move: hx; rewrite /K euclidean_norm_closed_ballE.
have hBK : Br `<=` K.
  move=> x; rewrite hDist /K euclidean_norm_closed_ballE; exact: ltW.
have [a ha] := @elliptic_continuous_field_compact_l2_finite R m H Q hH U K Br (D f)
  hK hKU hBK (elliptic_gradient_hilbert_continuous hSol.1).
change (Gnorm=a%:E) in ha.
split; first by rewrite ha ltry.
have hFMeas := @elliptic_restricted_continuous_field_measurable R m Y J hY U BR f hBR
  (norm_class_continuous hSol.1).
have hF0 := elliptic_l2_norm_nonnegative hbr hFMeas.
change (is_true (0<=Fnorm)%E) in hF0.
change (Onorm=om%:E) in hom.
change (Xnorm=ch%:E) in hch.
case: (eqVneq c 0)=> hc0.
- rewrite hc0 sqrtr0 !mul0r !mul0e adde0 hom hch -EFinM -EFinD lee_fin.
  exact: addr_ge0 hom0 (mulr_ge0 (ltW hGap) hch0).
have hcPos : 0<c by rewrite lt_neqAle eq_sym hc0 hc.
case hF : Fnorm=> [p | |].
- rewrite ha hom hch -!EFinM -!EFinD lee_fin.
  have h := @elliptic_weak_solution_finite_ball_estimate a p om ch ha hF hom hch.
  have hReorder : Num.sqrt c * Num.sqrt M * p / (rho-r) = (Num.sqrt c * Num.sqrt M / (rho-r)) * p by ring.
  by rewrite hReorder in h.
- have hPos : (0 < (((Num.sqrt c * Num.sqrt M) / (rho-r))%R)%:E)%E.
    rewrite lte_fin; apply: divr_gt0; last exact: hGap.
    apply: mulr_gt0; rewrite sqrtr_gt0.
    + exact: hcPos.
    + exact: lt_le_trans hcPos hcM.
  rewrite (gt0_muley hPos) hom hch -EFinM -EFinD addey.
  + exact: leey.
  + by [].
by move: hF0; rewrite hF.
Qed.
End WeakEstimate.

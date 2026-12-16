(** OpenAI (2026), Proposition 7.3. The part of the construction of the fits used in the gluing argument *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.

From Federer Require Import InnerConvex SubmanifoldCoordinateParametrisation
  SubmanifoldParametrisationStraightening NormCoordinateTangent.
From Allard Require Import AllardFiniteTangentProjector.
From Federer Require Import EuclideanHomOperator EuclideanHomRegularity ContinuousOperatorUP
  NormOperatorNormUP HomSpaceNormTopology LinearBasis HomInner HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardProjectionFormula AllardProjectionSmooth.
From OpenAI2026aer Require Import GluedOperator GluedProduct GluedJetPair
  GluedJetSubstitution OperatorCalculus.
From Federer Require Import NormRegularityFiniteSum.
From OpenAI2026aer Require Import GluedProjection.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean.
From Federer Require Import NormDifferentialChain NormDifferentialDirectional
  CriticalRelativeDifferentialLaws RelativeClassUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From OpenAI2026aer Require Import GluedTangentProjection TangentRegularity
  TangentTensor TensorTrace MeanField.
From Federer Require Import NormDifferentialSubtraction ProductInnerDifferential
  RealNormUP InnerNormedTopology InnerCauchy InnerNormInequalities HomNormBound.
From Allard Require Import AllardOrthogonalProjectors.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import ComparisonAdaptedProjections.
From OpenAI2026aer Require Import GluedSecondForm LiftMixed RelativeDerivative ShapeTrace.
From OpenAI2026aer Require Import GluedMeanDerivative GluedMinimal GluedJet
  GluedJetSmall GluedGeometric DescentScale.
From Federer Require Import CompleteMetricUP EuclideanOwnNormCompleteness
  CoveringFamilyUP MetricClosedBalls NormLinearDomainLaws MeasureSupport.
From OpenAI2026aer Require Import GluedValue GluedLayers GluedLimit
  GluedCurvatureLimit FailureTent TentGeometry InitialInfluence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedFits.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation H := (Hom (E m) (E l)).
Local Notation J := (Hom (E m) H).
Local Notation P := [the lmodType R of (H*J)%type].
Local Notation ON d s := (@euclidean_operator_norm R d s).
Local Notation GO d s := (@euclidean_operator_norm_is_norm R d s).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation he d := (@coordinate_basisP R d).
Local Notation e d := (@coordinate_basis R d).
Local Notation GH d s := (inner_norm_real_norm (@euclidean_hom_inner_productP R d s)).
Local Notation OJ := (@aer_glued_operator_norm R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation GJ := (@aer_glued_operator_metric R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation oj := (@aer_glued_operator_laws R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation NP := (@aer_glued_product_norm R H J (ON m l) OJ).
Local Notation GP := (@aer_glued_product_metric R H J (ON m l) OJ (GO m l) GJ).
Local Notation Id := (hom_of_linear (linear_id (E m))).
Local Notation L := (fun z : P => j + hom_comp i z.1).
Local Notation Q := (@aer_glued_projection R m l T p q frame).
Local Notation h z v := (p (Q z v)).
Local Notation phi := (@aer_glued_mean R m l T p q frame).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation fields := (@aer_glued_fields R (E m) (E l) (N m) (N l)
  (GN m) (ON m l) OJ (GO m l) GJ).
Variables (a : X n) (mu : set (X n) -> \bar R).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation ball u := (@metric_open_ball R (X n) a u).
Local Notation base u := (@metric_open_ball R (X m) 0 u).
Local Notation domain s := (base (s/4)).
Variables (h j0 : nat) (fail : set (X m * R)).
Local Notation tent := (aer_tent fail).
Local Notation k := h.+2.
Local Notation u := (2*j0-1)%N.
Local Notation radius := (aer_scale_radius 2).
Local Notation cell s d x := (domain s `&` [set z | N m (z-x) < radius s d/16]).
Local Notation family := (nat -> X m -> E m -> E l).


(** Source for [aer_glued_fits]: blueprint ce:fit and ce:center,
    eq:ce:accept and eq:ce:overlap. The gluing uses overlapping
    fits only at the same or at consecutive dyadic scales.
    Only the initial graph requires an absolute bound on its
    jet. We use the minimal graph equation on the smaller cells. *)
Definition aer_glued_fits :=
  exists (s e0 C B M : R) (F : family),
    [ /\ 0 < s <= 1, [ /\ 0 < e0, 0 < C, 0 < B & 0 < M ],
      @aer_glued_overlap R m (E l) (N l) (GN l) (domain s) s k u C tent F,
      (forall w, N m w <= s -> jet (domain s) (F 0%N w) k s B) &
      [ /\ forall d x, domain s x -> tent x <= radius s d/4 ->
        minimal (cell s d x) (F d x) &
        forall d z, ball e0 z -> measure_support mu z -> domain s (horizontal z) ->
          tent (horizontal z) <= radius s d/4 ->
          N l (vertical z-F d (horizontal z) (horizontal z)) <= M*(radius s d)^+j0 ] ].

(** Source for [aer_glued_base_domain]: blueprint ce:center.
    We take an open ball of one quarter the initial radius.
    It contains the centres needed in the proof. *)
Lemma aer_glued_base_domain (r : R) :
  0 < r ->
  [ /\ open (base r), is_inner_convex (base r), base r 0 &
    forall x, base r x <-> N m x < r ].
Proof.
move=> rp.
have same : base r = [set x : E m | N m (x-0) < r].
  by apply: funext=> x; rewrite /metric_open_ball /= (metric_sym (0:X m)) inner_metric_distanceE.
split.
- exact (@metric_open_ball_open R (X m) 0 r).
- by rewrite same; exact (@norm_open_ball_convex R (E m) (N m) (GN m) 0 r).
- by rewrite /metric_open_ball /= mdistxx.
by move=> x; rewrite same /= subr0.
Qed.

Hypotheses (mp : (0 < m)%N) (hp : (4 <= h)%N) (jp : (h.+4 <= j0)%N)
  (limits : aer_failure_limits fail 2) (bound : forall x r, fail (x,r) -> r <= 1).

(** Source for [aer_glued_fits_limit]: blueprint ce:center,
    eq:ce:geometry. Sum the differences of the smooth partitions.
    Evaluate the limit and the fit at the same horizontal base
    point to get the support bound. *)
Theorem aer_glued_fits_limit :
  aer_glued_fits ->
  exists (s D C : R) (f : E m -> E l),
    [ /\ 0 < s <= 1, 0 < D /\ 0 < C, norm_class (GN m) (GN l) (domain s) f k,
      (forall d x, domain s x -> tent x <= radius s d/4 ->
        exists g, minimal (cell s d x) g /\
          jet (cell s d x) (fun y => f y-g y) k (radius s d) (D*(radius s d)^+u)) &
      exists b, 0 < b /\ forall z, ball b z -> measure_support mu z ->
        N l (vertical z-f (horizontal z)) <= C*(tent (horizontal z))^+j0 ].
Proof.
move=> [s [e0 [C [B [M [F [small [ep cp bp Mp] match0 initial [fit height]]]]]]]].
have sp := (andP small).1.
have sr : 0 < s/4 by rewrite divr_gt0.
have [oa convex origin range] := aer_glued_base_domain sr.
have interior x (ax : domain s x) := (norm_domain_interior_neighbourhood (GN m) _ x).2
  ((inner_norm_openP (IP m) _).1 oa _ ax).
have inside x (ax : domain s x) := ltW ((range x).1 ax).
have lip x y : tent x-tent y <= N m (x-y).
  exact (le_trans (ler_norm _) (aer_tent_lipschitz ler01 bound _ _)).
have pos : (0 < j0)%N := leq_trans (isT : (1 <= h.+4)%N) jp.
have jp0 : (1 <= j0)%N := leq_trans (ltn0Sn _) jp.
have hu : (j0 <= u)%N by rewrite mul2n -addnn -addnBA // leq_addr.
have large : (k < u)%N := leq_trans (leq_trans (leqnSn h.+3) jp) hu.
have [f [D [dp cf tail]]] := @aer_glued_limit R m (E l) (N l) (GN l) (domain s) s
  k u C B tent F mp interior small inside cp lip match0 bp initial convex
  (@euclidean_own_norm_complete R l) large.
exists s,D,((M+D)*8^+j0),f; split=> //.
- split=> //; by rewrite mulr_gt0 ?addr_gt0 ?exprn_gt0.
- move=> d x ax low; exists (F d x); split; [exact (fit d x ax low)|exact (tail d x ax low)].
exists (Num.min e0 (s/4)); split; first by rewrite lt_min ep sr.
move=> z; rewrite /metric_open_ball /= lt_min=> /andP[ez low] sz.
have ax : domain s (horizontal z).
  apply/(range _).2.
  rewrite metric_sym inner_metric_distanceE in low.
  exact (le_lt_trans (menne_projection_contract (mk2_8_2_projections_menne frame) (z-a)).1 low).
have [nn limit] := aer_tent_size limits bound (horizontal z).
have size : 0 <= tent (horizontal z) <= s/4 by rewrite (andP nn).1 (le_trans limit (inside _ ax)).
have order : (0 < j0 <= u)%N by rewrite pos hu.
exact (@aer_glued_value R m (E l) (N l) (GN l) (domain s) s k u tent F f D M j0
  (horizontal z) (vertical z) order small (ltW dp) (ltW Mp) ax size
  (fun d => tail d _ ax) (fun d => height d z ez sz ax)).
Qed.
End GluedFits.

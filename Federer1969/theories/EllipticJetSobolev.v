(** Federer (1969), 5.2.5, p. 539, with the erratum's
    half-radius ball. Apply 5.2.4 to the actual higher
    derivative field in its normalized Hilbert space.
    The grouped identity converts its squared integrals
    into the original higher jet norms. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerNorm InnerMetric InnerProductUP HilbertFormCompactness
  NormClassOneUP NormRegularity NormDifferentialUP NormOpenDomainLaws
  NormClassHigherUP NormClassHigherRestriction NormClassHigherFields NormHigherDifferentialLocal
  ContinuousMultilinearSealed CoveringFamilyUP SummableRealFunctionUP MeasureSubsetIntegral
  SobolevHilbertDifferential SobolevDerivativeLengthOnBall SobolevTaylorFinite SobolevTaylorConstants
  EllipticJetFields EllipticJetBallNorm HarmonicGroupedL2.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticJetSobolev.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set X.
Variable f : X -> Y.
Local Notation jet q := (@elliptic_jet R m k U f q).
Local Notation len q := (@elliptic_jet_ball_length R m k U f q).
Local Notation norm q b r := (@elliptic_jet_ball_l2_norm R m k U f q b r).

(** Source for [elliptic_jet_sobolev_finite]: Federer 5.2.5,
    p. 539, first inequality in the calculation beginning
    with 5.2.4 applied to D^q f. The printed factorial
    weights refer to the original higher derivatives. *)
Theorem elliptic_jet_sobolev_finite (q N : nat) (b : T) (r : R) (a : nat -> R) :
  0 < r -> (m < N.+1+N.+1)%N -> metric_open_ball b r `<=` [set x : T | U x] ->
  norm_class_all_orders GX GY U f ->
  (forall i, (i <= N.+1)%N -> norm (q+i)%N b r = (a i)%:E) ->
  exists g : nat -> R,
    (forall i, 0 <= g i) /\
    len q b <= \sum_(i < N.+2) (2*N.+1%:R)*sobolev_taylor_coefficient m i r*g i /\
    forall i, (i <= N.+1)%N ->
      Num.sqrt (q`!%:R) * Num.sqrt (i`!%:R) * g i = Num.sqrt ((q+i)`!%:R) * a i.
Proof.
move=> hr hm2 hBU hf ha.
have [H [hH [hLength hGroup]]] := @elliptic_jet_hilbert_regular R m k U f q hf.
pose NH := inner_norm hH.
pose GH := inner_norm_real_norm hH.
pose P j := @ContinuousMultilinear.space R j X (Z q) NX NH GX GH.
pose ev j := @ContinuousMultilinear.evaluation R j X (Z q) NX NH GX GH.
pose PN j := @ContinuousMultilinear.norm R j X (Z q) NX NH GX GH.
have hP j := @ContinuousMultilinear.laws R j X (Z q) NX NH GX GH.
pose B := metric_open_ball b r.
have hB : forall x, B x -> norm_domain_interior NX B x.
  have hNorm : B = [set x : T | NX (x-b) < r] := @sobolev_ball_norm_notation R m b r.
  by rewrite hNorm; exact: (@norm_open_ball_domain_interior R X NX GX b r).
have hGClass := @norm_class_higher_open_restriction R X (Z q) NX NH GX GH P ev PN hP
  U B (jet q) N.+1 hBU hB (hGroup N.+1).1.
have [D [hD hDCont]] := @norm_class_higher_fields R X (Z q) NX NH GX GH P ev PN hP
  B (jet q) N.+1 hGClass.
pose F i := @sobolev_derivative_length_on_ball R X (Z q) (P i)
  (@euclidean_inner_product R m) H hX hH m i e (ev i) b r (D i).
have hEqFact i (hi : (i <= N.+1)%N) x (hx : B x) :
    (q+i)`!%:R * (len (q+i)%N x)^+2 = (q`!%:R*i`!%:R) * (F i x)^+2.
  have hJet := (@norm_higher_differential_open_restriction R X (Z q) NX NH GX GH
    P ev PN hP i U B (jet q) hBU hB x hx (D i x)).2 (hD i hi x hx).
  have hGroupI := (hGroup i).2 x (D i x) (hBU x hx) hJet.
  rewrite /F (@sobolev_derivative_length_on_ballE R X (Z q) (P i)
    (@euclidean_inner_product R m) H hX hH m i e (ev i) b r (D i) x hx).
  by rewrite mulrA in hGroupI.
have hTerm i : exists t : R, 0 <= t /\ ((i <= N.+1)%N ->
    is_measure_subset_integral mu B (real_total_integrand (fun x => (F i x)^+2)) (t^+2)%:E /\
    Num.sqrt (q`!%:R)*Num.sqrt (i`!%:R)*t = Num.sqrt ((q+i)`!%:R)*a i).
  case: (leqP i N.+1)=> hi; last by exists 0; split=> //; rewrite leqNgt hi.
  have [ha0 hI] := @elliptic_jet_ball_finite_square_integral R m k U f hf (q+i)%N b r (a i)
    hBU (ha i hi).
  have hc : (0 < (q+i)`!%:R :> R) by rewrite ltr0n fact_gt0.
  have hq : (0 < q`!%:R :> R) by rewrite ltr0n fact_gt0.
  have hi0 : (0 < i`!%:R :> R) by rewrite ltr0n fact_gt0.
  have hd := mulr_gt0 hq hi0.
  have [t [ht [hJ hId]]] := @harmonic_factorial_local_norm_transfer R T mu hm B
    (len (q+i)%N) (F i) (a i) _ _ ha0 hc hd (hEqFact i hi) hI.
  exists t; split=> // _; split=> //.
  rewrite (@sqrtrM R _ _ (ltW hq)) in hId.
  exact: esym hId.
have [g hg] := choice hTerm.
exists g; split; first by move=> i; exact: (hg i).1.
split; last by move=> i hi; exact: ((hg i).2 hi).2.
have hSob := @sobolev_taylor_finite_square_integrals R m (Z q) H hH b r P ev PN hP
  (jet q) D N g hr hm2 hD hDCont (fun i => (hg i).1) (fun i hi => ((hg i).2 hi).1).
rewrite hLength in hSob.
exact: hSob.
Qed.
End EllipticJetSobolev.

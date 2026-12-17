(** Federer (1969), 4.3.16, pp. 455–457. The sequence of
    rescalings converges in the original local flat neighbourhoods.
    Evaluation on each smooth compact test is continuous. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates NormOpenDomainLaws NormBoundedLinearTopology
  SmoothTestEvaluation SmoothTestTopology SmoothCompactSet SmoothCompactNeighbourhoods
  CurrentSpaces CurrentBoundary CurrentSupportGeometry CurrentSupportAgreement
  CurrentEvaluation CurrentTestExteriorDerivative CurrentCoefficientNorms
  CurrentMassSealed CurrentMassBasic CurrentMassTestBound
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions FlatCurrentsUP
  LocalFlatCurrentNeighbourhood LocalFlatCurrentTopology CurrentTangentLocalFlat
  CurrentTangentRescaling CurrentOrientedCone.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentSequence.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation DT p := (@current_test_space R h2 n Full hFull p).
Local Notation Loc := (@is_locally_integral_flat_current R h2 n Full hFull m).
Local Notation testSpt p := (@current_test_support R h2 n p Full hFull).
Local Notation action p := (@current_value R h2 n Full hFull p).
Local Notation bd := (@current_boundary R h2 n m Full hFull).
Local Notation d := (@current_test_exterior_derivative R h2 n m Full hFull).
Local Notation Near := (@current_local_flat_near R h2 n m).
Local Notation Rescale b r hr T := (@current_tangent_rescale R h2 n m b r hr T).
Local Notation G := (@local_flat_current_group R h2 n m Full hFull).

(** Source for [is_current_local_flat_sequence_limit]: sequential
    convergence in the original neighbourhoods of Federer 4.3.16,
    pp. 455–456. *)
Definition is_current_local_flat_sequence_limit (f : nat -> C m) (T : C m) : Prop :=
  forall (W : set XT), open W -> compact (closure W) ->
    forall delta : R, 0 < delta -> exists J : nat,
      forall j, (J <= j)%N -> Near W delta (f j - T).

(** Source for [current_local_flat_sequence_limit_cvg]: the same
    sequence convergence expressed using the local flat topology
    of Federer 4.3.16, pp. 455–456. *)
Lemma current_local_flat_sequence_limit_cvg (f : nat -> G) (T : G) :
  is_current_local_flat_sequence_limit (fun j => local_flat_current_value (f j)) (local_flat_current_value T) <->
  (f @ eventually --> T).
Proof.
split.
- move=> hF A [[W delta] [hW [hC [_ hdelta]]] hA].
  have [J hJ] := hF W hW hC delta hdelta.
  exists J; first exact: Logic.I.
  move=> j hj; apply: hA; exact: hJ.
- move=> hF W hW hC delta hdelta.
  pose A := [set S : G | Near W delta (local_flat_current_value S - local_flat_current_value T)].
  have hA : nbhs T A.
    exists (W,delta); first by split; [exact: hW|split; [exact: hC|split]].
    by move=> S hS.
  have [J _ hJ] := hF A hA.
  by exists J.
Qed.

(** Source for [current_local_flat_near_test_bound]: evaluation on
    a smooth test supported in the test region of 4.3.16, p. 455.
    Use boundary evaluation and the mass bound of 4.1.7, pp. 355–358. *)
Lemma current_local_flat_near_test_bound (phi : DT m) (W : set XT) :
  testSpt m phi `<=` W ->
  exists c : R, 0 < c /\ forall (Q : C m) (eps : R),
    Near W (eps/c) Q -> `|action m Q phi| < eps.
Proof.
move=> hW.
have [a [ha hPhi]] := @current_test_positive_comass_bound R h2 n m Full hFull phi.
have [b [hb hDPhi]] := @current_test_positive_comass_bound R h2 n m.+1 Full hFull (d phi).
pose c := Num.max a b.
have hc : 0 < c by rewrite /c lt_max ha.
exists c; split=> // Q eps [A [B [hA [hB [hMass hOff]]]]].
have [u [hu eU]] := current_finite_mass_value
  (rectifiable_current_is_flat_finite_mass hA).2.
have [v [hv eV]] := current_finite_mass_value
  (rectifiable_current_is_flat_finite_mass hB).2.
have e0 : action m (Q - A - bd B) phi = 0.
  apply: current_test_disjoint_support_zero => x hx hPhiX.
  exact: hOff x hx (hW x hPhiX).
have e : action m Q phi = action m A phi + action m.+1 B (d phi).
  rewrite !linearB in e0.
  change (action m Q phi - action m A phi - action m (bd B) phi = 0) in e0.
  rewrite current_boundary_evaluation in e0.
  apply/eqP; rewrite -subr_eq0 opprD addrA; exact/eqP.
have hU : `|action m A phi| <= a * u :=
  @current_finite_mass_test_bound R h2 n m Full hFull A phi a u eU ha hPhi.
have hV : `|action m.+1 B (d phi)| <= b * v :=
  @current_finite_mass_test_bound R h2 n m.+1 Full hFull B (d phi) b v eV hb hDPhi.
rewrite e.
apply: le_lt_trans (ler_normD _ _) _.
apply: le_lt_trans (lerD hU hV) _.
have haC : a <= c by rewrite /c le_max lexx.
have hbC : b <= c by rewrite /c le_max lexx orbT.
apply: le_lt_trans (lerD (ler_wpM2r hu haC) (ler_wpM2r hv hbC)) _.
rewrite -mulrDr mulrC -ltr_pdivlMr //.
by move: hMass; rewrite eU eV -EFinD lte_fin.
Qed.

(** Source for [current_local_flat_sequence_limit_weak]: local flat
    sequence convergence in 4.3.16, pp. 455–456, gives convergence
    on each original compact smooth test. *)
Lemma current_local_flat_sequence_limit_weak f T :
  is_current_local_flat_sequence_limit f T ->
  forall (phi : DT m) eps, 0 < eps -> exists J : nat,
    forall j, (J <= j)%N -> `|action m (f j) phi - action m T phi| < eps.
Proof.
move=> hLimit phi eps hE.
pose KSpace k := @current_smooth_space_laws R h2 n Full hFull k.
have [A hA] := smooth_test_support_bound (KSpace m) phi.
have [K hK] := @smooth_compact_neighbourhood_exists R X N hN n
  (@coordinate_basis R n) (@coordinate_basisP R n) Full hFull A.
pose W := @interior XT (smooth_compact_carrier K).
have hW : open W := open_interior _.
have hKW : @closure XT W `<=` smooth_compact_carrier K.
  have hClosed : @closed XT (smooth_compact_carrier K) :=
    compact_closed (@metric_hausdorff R XT) (smooth_compact_is_compact K).
  have h := @closureS XT _ _ (@interior_subset XT (smooth_compact_carrier K)).
  rewrite -((@closure_id XT _).1 hClosed) in h.
  exact: h.
have hCW : compact (@closure XT W) :=
  @subclosed_compact XT (@closure XT W) (smooth_compact_carrier K)
    (@closed_closure XT W) (smooth_compact_is_compact K) hKW.
have hPW : testSpt m phi `<=` W.
  move=> x hx.
  exact: ((@norm_domain_interior_neighbourhood R X N hN
    (smooth_compact_carrier K) x).1 (hK x (hA x hx))).
have [c [hc hTest]] := current_local_flat_near_test_bound hPW.
have [J hJ] := hLimit W hW hCW (eps/c) (divr_gt0 hE hc).
exists J=> j hj.
have h := hTest _ _ (hJ j hj).
by rewrite linearB in h.
Qed.

(** Source for [current_local_flat_sequence_limit_unique]: the
    limit in 4.3.16, pp. 455–457, is determined by the original
    smooth test values. *)
Lemma current_local_flat_sequence_limit_unique f S T :
  is_current_local_flat_sequence_limit f S ->
  is_current_local_flat_sequence_limit f T -> S = T.
Proof.
move=> hS hT; apply: current_values_extensional=> phi.
apply/eqP; rewrite -subr_eq0 -normr_eq0.
set eps := `|action m S phi - action m T phi|.
case he0: (eps == 0)=> //.
have he : 0 < eps by rewrite lt0r he0 /eps normr_ge0.
have h2e : 0 < eps/2 by rewrite divr_gt0 ?ltr0n.
have [I hI] := current_local_flat_sequence_limit_weak hS phi h2e.
have [J hJ] := current_local_flat_sequence_limit_weak hT phi h2e.
pose k := maxn I J.
have hI' := hI k (leq_maxl I J).
have hJ' := hJ k (leq_maxr I J).
have hlt : eps < eps.
  have e : eps = `|(action m S phi - action m (f k) phi) +
      (action m (f k) phi - action m T phi)| by rewrite subrKA.
  rewrite {1}e.
  apply: le_lt_trans (ler_normD _ _) _.
  rewrite [`|action m S phi - action m (f k) phi|]distrC [eps]splitr.
  exact: ltrD hI' hJ'.
by rewrite ltxx in hlt.
Qed.

(** Source for [current_tangent_scales_escape]: positive scales
    tend to infinity as in Federer 4.3.16, p. 456. *)
Definition current_tangent_scales_escape (r : nat -> R) : Prop :=
  forall L : R, 0 < L -> exists J : nat, forall j, (J <= j)%N -> L <= r j.

(** Source for [is_oriented_tangent_cone]: the definition in
    Federer 4.3.16, p. 456. The source and limit belong to the
    original locally flat class, and the limit is dilation invariant. *)
Definition is_oriented_tangent_cone (T : C m) (b : X) (Q : C m) : Prop :=
  Loc T /\ Loc Q /\ @is_oriented_current_cone R h2 n m Q /\
  exists (r : nat -> R) (hr : forall j, 0 < r j),
    current_tangent_scales_escape r /\
    is_current_local_flat_sequence_limit (fun j => Rescale b (r j) (hr j) T) Q.
End CurrentTangentSequence.

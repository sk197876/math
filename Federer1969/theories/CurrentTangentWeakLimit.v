(** Federer (1969), 4.3.16, pp. 455–457. Convergence in the
    local flat neighbourhoods gives convergence on each actual
    smooth compact test, by evaluating its derivative on the filling. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  NormBoundedLinearTopology
  HilbertFormCompactness FiniteCoordinates CurrentSpaces CurrentBoundary
  CurrentSupportGeometry CurrentSupportAgreement CurrentEvaluation
  SmoothTestEvaluation
  CurrentTestExteriorDerivative CurrentCoefficientNorms CurrentMassSealed
  CurrentMassBasic CurrentMassTestBound
  SmoothTestTopology SmoothCompactSet SmoothCompactNeighbourhoods
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  CurrentTangentLocalFlat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentWeakLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation DT p := (@current_test_space R h2 n Full hFull p).
Local Notation testSpt p := (@current_test_support R h2 n p Full hFull).
Local Notation action p := (@current_value R h2 n Full hFull p).
Local Notation bd := (@current_boundary R h2 n m Full hFull).
Local Notation d := (@current_test_exterior_derivative R h2 n m Full hFull).

(** Source for [current_local_flat_implies_weak_at_infinity]:
    the local flat topology of 4.3.16, pp. 455–457, implies
    convergence on the original smooth compact tests of 4.1.1. *)
Theorem current_local_flat_implies_weak_at_infinity
    (f : forall r : R, 0 < r -> C m) (T : C m) :
  @is_current_local_flat_limit_at_infinity R h2 n m f T ->
  forall (phi : DT m) (eps : R), 0 < eps -> exists L : R, 0 < L /\
    forall r (hr : 0 < r), L <= r ->
      `|action m (f r hr) phi - action m T phi| < eps.
Proof.
move=> hLimit phi eps hE.
pose KSpace k := @current_smooth_space_laws R h2 n Full hFull k.
have [J hJ] := smooth_test_support_bound (KSpace m) phi.
have [K hK] := @smooth_compact_neighbourhood_exists R X N hN n
  (@coordinate_basis R n) (@coordinate_basisP R n) Full hFull J.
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
    (smooth_compact_carrier K) x).1 (hK x (hJ x hx))).
have [a [ha hPhi]] := @current_test_positive_comass_bound R h2 n m
  Full hFull phi.
have [b [hb hDPhi]] := @current_test_positive_comass_bound R h2 n m.+1
  Full hFull (d phi).
pose c := Num.max a b.
have hc : 0 < c by rewrite /c lt_max ha.
have hd : 0 < eps / c := divr_gt0 hE hc.
have [L [hL hNear]] := hLimit W hW hCW (eps / c) hd.
exists L; split; first exact hL.
move=> r hr hR.
have [A [B [hA [hB [hMass hOff]]]]] := hNear r hr hR.
have [u [hu eU]] := current_finite_mass_value
  (rectifiable_current_is_flat_finite_mass hA).2.
have [v [hv eV]] := current_finite_mass_value
  (rectifiable_current_is_flat_finite_mass hB).2.
have e0 : action m (f r hr - T - A - bd B) phi = 0.
  apply: current_test_disjoint_support_zero => x hx hPhiX.
  exact: hOff x hx (hPW x hPhiX).
have e : action m (f r hr) phi - action m T phi =
    action m A phi + action m.+1 B (d phi).
  rewrite !linearB in e0.
  change (action m (f r hr) phi - action m T phi - action m A phi -
    action m (bd B) phi = 0) in e0.
  rewrite current_boundary_evaluation in e0.
  apply/eqP; rewrite -subr_eq0 opprD addrA; exact/eqP.
have hU : `|action m A phi| <= a * u :=
  @current_finite_mass_test_bound R h2 n m Full hFull A phi a u eU ha hPhi.
have hV : `|action m.+1 B (d phi)| <= b * v :=
  @current_finite_mass_test_bound R h2 n m.+1 Full hFull B (d phi)
    b v eV hb hDPhi.
rewrite e.
apply: le_lt_trans (ler_normD _ _) _.
apply: le_lt_trans (lerD hU hV) _.
have haC : a <= c by rewrite /c le_max lexx.
have hbC : b <= c by rewrite /c le_max lexx orbT.
apply: le_lt_trans (lerD (ler_wpM2r hu haC) (ler_wpM2r hv hbC)) _.
rewrite -mulrDr mulrC -ltr_pdivlMr //.
by move: hMass; rewrite eU eV -EFinD lte_fin.
Qed.
End CurrentTangentWeakLimit.

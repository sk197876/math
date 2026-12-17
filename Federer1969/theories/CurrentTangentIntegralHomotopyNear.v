(** Federer (1969), 4.3.16, p. 457. For a compact integral
    representative, the straight homotopy gives integer witnesses
    for the local flat difference of the two images. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormDifferentialLipschitzBound EuclideanHomOperator ContinuousOperatorNorm HomSpaceTopology
  EuclideanLebesgueDimensions Rademacher MeasureAlmostUP MeasureAlmostBasic
  LipschitzUP LipschitzBasic CurrentCompactMajorantApproximationUP
  CurrentSpaces CurrentBoundary CurrentMassSealed CurrentMassBasic
  CurrentSupportGeometry CurrentSupportExtensionality CurrentMassFiniteAlgebra
  SmoothCompactSet FlatCurrentsUP FlatCurrentBoundary CurrentLocallyFlatBoundary
  CurrentFlatLipschitzPushforwardSealed CurrentLipschitzAffineChainSealed
  CurrentLipschitzAffineHomotopyFormula CurrentTangentCompactHomotopy
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentUnionInclusions
  IntegralCurrentUnionGroups RectifiableCurrentBasic TopologicalGroupUP
  LocalFlatCurrentNeighbourhood.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentIntegralHomotopyNear.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n p : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation T i := (real_norm_metric_space (hN i)).
Local Notation I i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i d := (@current_space R h2 i (Full i) (hFull i) d).
Local Notation M i d := (@CurrentMass.value R h2 i d (Full i) (hFull i)).
Local Notation bd i d := (@current_boundary R h2 i d (Full i) (hFull i)).
Local Notation spt i d := (@current_support R h2 i (Full i) (hFull i) d).
Local Notation Flat i d := (@is_flat_current R h2 i d (Full i) (hFull i)).
Local Notation Int i d := (@is_integral_current R h2 i (Full i) (hFull i) d).
Local Notation Rect i d := (@is_rectifiable_current R h2 i (Full i) (hFull i) d).
Local Notation Near d := (@local_flat_current_near R h2 p d (Full p) (hFull p)).
Local Notation Range := (fun (_ : X n) (_ : True) => (Logic.I : True)).
Local Notation Band := (fun (_ : R) (_ : X n) _ _ => (Logic.I : True)).
Local Notation Img d f hf Q hQ := (@CurrentFlatLipschitzPushforward.value R h2 n p d
  (Full n) (Full p) (hFull n) (hFull p) f Range hf Q hQ).
Local Notation H d f g hf hg Q hQ := (@CurrentLipschitzAffineChain.value R h2 n p d
  (Full n) (Full p) (hFull n) (hFull p) f g hf hg Q hQ Band).

(** Source for [current_whole_lipschitz_ae_differential_cap]: the
    common constant used in the homotopy of Federer 4.3.16, p. 457.
    The a.e. derivative comes from 3.1.6, p. 216, and its norm
    bound is the Lipschitz estimate of 3.2.3, p. 244. *)
Lemma current_whole_lipschitz_ae_differential_cap (f : X n -> X p) L :
  @is_metric_lipschitz_bound R (T n) (T p) (Full n) f L ->
  @is_current_ae_differential_majorant R n p (Full n) f (fun _ => L).
Proof.
move=> hLip.
have hLip' : @is_metric_lipschitz_bound R (I n) (I p) (Full n) f L.
  split; first exact: hLip.1.
  move=> x y _ _; rewrite !inner_metric_distanceE.
  by have h := hLip.2 x y Logic.I Logic.I; rewrite !real_norm_metric_distanceE in h.
have hD := @federer_3_1_6 R n p f (metric_lipschitz_of_bound hLip').
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n) _ hD)=> x [D hDx] _.
exists D; split; first exact: hDx.
apply: hom_operator_norm_least; first exact: hLip.1.
apply: (@norm_differential_global_lipschitz_bound R (X n) (X p) (N n) (N p)
  (hN n) (hN p) f x D L hDx)=> y z.
by have h := hLip.2 y z Logic.I Logic.I; rewrite !real_norm_metric_distanceE in h.
Qed.

(** Source for [current_tangent_integral_homotopy_cost]: the
    two masses in the straight homotopy on p. 457 of Federer
    4.3.16, with the original 4.1.14 bound (p. 371). *)
Definition current_tangent_integral_homotopy_cost d (P : C n d) L : \bar R :=
  (((L^+d)%:E * M n d P) + (match d as k return C n k -> \bar R with
     | 0%N => fun _ => 0%E
     | j.+1 => fun P0 => ((L^+j)%:E * M n j (bd n j P0))%E
     end P))%E.
Local Notation Cost := current_tangent_integral_homotopy_cost.

(** Source for [current_tangent_integral_homotopy_cost_value]: the
    finite mass and boundary mass of the compact integral representative
    in the homotopy on p. 457 of Federer 4.3.16, by 4.1.24, pp. 381–382. *)
Lemma current_tangent_integral_homotopy_cost_value d (P : C n d) L :
  Int n d P -> 0 <= L -> exists c : R, 0 <= c /\ Cost P L = c%:E.
Proof.
move=> [K hPK] hL.
have hMass := (rectifiable_current_is_flat_finite_mass
  (@integral_current_is_rectifiable R h2 n d (Full n) (hFull n) P (ex_intro _ K hPK))).2.
have [a [ha eA]] := current_finite_mass_value hMass.
case: d P hPK hMass eA=> [|j] P hPK hMass eA.
- exists a; split=> //.
  by rewrite /Cost /= eA expr0 mul1e adde0.
- have hB := @integral_current_boundary_supported R h2 n (Full n) (hFull n) K j P hPK.
  have hBM := (rectifiable_current_is_flat_finite_mass
    (@integral_current_is_rectifiable R h2 n j (Full n) (hFull n) _ (ex_intro _ K hB))).2.
  have [b [hb eB]] := current_finite_mass_value hBM.
  exists (L^+j.+1*a+L^+j*b); split.
    by rewrite addr_ge0 ?mulr_ge0 ?exprn_ge0.
  by rewrite /Cost /= eA eB -!EFinM -EFinD.
Qed.

(** Source for [current_tangent_integral_homotopy_near]: the
    compact integral case of image convergence in Federer 4.3.16,
    p. 457. Both the boundary and residual are the actual homotopy
    currents of 4.1.14, p. 371. *)
Theorem current_tangent_integral_homotopy_near d (P : C n d) (hP : Int n d P)
    (f g : X n -> X p)
    (hf : @is_locally_metric_lipschitz R (T n) (T p) (Full n) f)
    (hg : @is_locally_metric_lipschitz R (T n) (T p) (Full n) g)
    (K : smooth_compact_set (hN n) (Full n)) (L e delta : R) (W : set (T p)) :
  @is_integral_current_supported_in R h2 n (Full n) (hFull n) d K P ->
  @is_metric_lipschitz_bound R (T n) (T p) (Full n) f L ->
  @is_metric_lipschitz_bound R (T n) (T p) (Full n) g L -> 0 <= e ->
  (forall x, smooth_compact_carrier K x -> N p (g x-f x) <= e) ->
  (e%:E * Cost P L < delta%:E)%E ->
  let hQ := (rectifiable_current_is_flat_finite_mass (integral_current_is_rectifiable hP)).1 in
  Near d W delta (Img d g hg P hQ-Img d f hf P hQ).
Proof.
move=> hPK hL hL' he hDisp hMass hQ.
have hF := @current_whole_lipschitz_ae_differential_cap f L hL.
have hG := @current_whole_lipschitz_ae_differential_cap g L hL'.
have hR := integral_current_is_rectifiable_supported hPK.
have hSupp := rectifiable_current_support hR.
have [hRect hBound] := @current_tangent_compact_homotopy_mass R h2 n p f g hf hg d
  P hQ L e (ex_intro _ K hR) hL.1 hF hG (fun x hx => @hDisp x (@hSupp x hx)).
case: d P hP hPK hQ hR hSupp hRect hBound hMass=> [|j] P hP hPK hQ hR hSupp hRect hBound hMass.
- pose S := H 0 f g hf hg P hQ.
  exists 0, S; split.
    exact: (subgroup_unit (@rectifiable_current_union_subgroup R h2 p 0 (Full p) (hFull p))).
  split; first exact: hRect.
  split.
    rewrite current_mass_zero add0e.
    apply: le_lt_trans hBound _.
    by move: hMass; rewrite /Cost /= ?expr0 ?mul1e adde0 ?mulr1.
  have e0 := @current_lipschitz_affine_homotopy_zero_formula R h2 n p
    (Full n) (Full p) (hFull n) (hFull p) f g Range Range hf hg P hQ Band.
  change (Img 0 g hg P hQ-Img 0 f hf P hQ = bd p 0 S) in e0.
  rewrite e0 subr0 subrr.
  move=> x hx _.
  exact: ((@current_empty_support_iff_zero R h2 p 0 (Full p) (hFull p) 0).2 erefl x hx).
- pose S := H j.+1 f g hf hg P hQ.
  have hIntBd := @integral_current_boundary_supported R h2 n (Full n) (hFull n) K j P hPK.
  have hRB := integral_current_is_rectifiable_supported hIntBd.
  pose hBQ := @flat_current_boundary R h2 n j (Full n) (hFull n) P hQ.
  pose A := H j f g hf hg (bd n j P) hBQ.
  have hSuppB := rectifiable_current_support hRB.
  have [hRectB hBoundB] := @current_tangent_compact_homotopy_mass R h2 n p f g hf hg j
    (bd n j P) hBQ L e (ex_intro _ K hRB) hL.1 hF hG (fun x hx => @hDisp x (@hSuppB x hx)).
  exists A, S; split=> //; split=> //; split.
    apply: le_lt_trans (leeD hBoundB hBound) _.
    have hL0 : 0 <= L := hL.1.
    have hC0 k : (0 <= (L^+k)%:E)%E.
      change (((0:R)%:E <= (L^+k)%:E)%E); rewrite lee_fin.
      exact: (exprn_ge0 k hL0).
    have hP0 := mule_ge0 (hC0 j.+1) (current_mass_nonnegative P).
    have hB0 := mule_ge0 (hC0 j) (current_mass_nonnegative (bd n j P)).
    by move: hMass; rewrite /Cost /= (ge0_muleDr _ hP0 hB0) !muleA -!EFinM addeC.
  have e1 := @current_lipschitz_affine_homotopy_positive_formula R h2 n p
    (Full n) (Full p) (hFull n) (hFull p) f g Range Range hf hg j P hQ Band.
  change (Img j.+1 g hg P hQ-Img j.+1 f hf P hQ = bd p j.+1 S+A) in e1.
  rewrite e1 addrK subrr.
  move=> x hx _.
  exact: ((@current_empty_support_iff_zero R h2 p j.+1 (Full p) (hFull p) 0).2 erefl x hx).
Qed.
End CurrentTangentIntegralHomotopyNear.

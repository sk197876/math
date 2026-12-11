(** Federer (1969), 5.2.5, pp. 539–540. The bound of
    [elliptic_jet_directional_bound] for the derivative of D^p f,
    with the Hilbert norm on the whole target identified with the
    normalized Hilbert length of 1.10.6, p. 49. The proof is that
    of [elliptic_jet_directional_bound], whose statement records
    the identity only at the values of D^p f. *)
From mathcomp Require Import all_boot all_order all_algebra reals
  classical_sets.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanStiefelInnerSplitting InnerNorm InnerProductUP
  HilbertFormCompactness RealNormUP NormRegularity NormClassOneUP
  NormDifferentialUP NormHigherDifferentialUP NormHigherDifferentialFirst
  NormHigherDifferentialSymmetricForm ContinuousMultilinearSealed
  ContinuousMultilinearOne LinearBasis SymmetricForms SymmetricFormInner
  SymmetricFormHilbertBounds SobolevHilbertDifferential EllipticJetFields
  EllipticJetBallNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section EllipticJetDirectionalLengthBound.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation e := (@coordinate_basis R m).
Local Notation Z n := (@ContinuousMultilinear.space R n X Y NX NY GX GY).
Variables (U : set X) (f : X -> Y).
Variable p : nat.
Local Notation J := (@elliptic_jet R m k U f p).
Local Notation L i := (@elliptic_jet_ball_length R m k U f i).

(** Source for [elliptic_jet_directional_length_bound]: the
    second bound at all points of the smaller ball in
    Federer 5.2.5, p. 539, after passing to the norm of
    the first differential of D^p f. The factor
    sqrt(p+1) converts the two Hilbert normalizations. *)
Theorem elliptic_jet_directional_length_bound :
  norm_class_all_orders GX GY U f ->
  exists (H : Z p -> Z p -> R) (hH : is_inner_product H) (D : X -> Hom X (Z p)),
    (forall z, inner_norm hH z =
      sobolev_hilbert_differential_length hY e
        (@ContinuousMultilinear.evaluation R p X Y NX NY GX GY) z) /\
    (forall x, U x -> has_norm_differential NX (inner_norm hH) U J x (D x)) /\
    forall x, U x -> forall v,
      inner_norm hH (D x v) <= Num.sqrt (p.+1%:R : R)*L p.+1 x*NX v.
Proof.
move=> hf.
have [H [hH [hL hReg]]] := @elliptic_jet_hilbert_regular R m k U f p hf.
pose NH := inner_norm hH.
pose G := inner_norm_real_norm hH.
pose P i := @ContinuousMultilinear.space R i X (Z p) NX NH GX G.
pose ev i := @ContinuousMultilinear.evaluation R i X (Z p) NX NH GX G.
pose PN i := @ContinuousMultilinear.norm R i X (Z p) NX NH GX G.
have hP i := @ContinuousMultilinear.laws R i X (Z p) NX NH GX G.
have [hC hGroup] := hReg 1%N.
have [_ [Q [hQ _]]] := hC.
pose op := @continuous_multilinear_one_operator R X (Z p) (P 1%N) NX NH (ev 1%N)
  (PN 1%N) (hP 1%N).
pose D x := op (Q x).
have hLx x : NH (J x) = L p x := hL (J x).
have hDx x (hx : U x) : has_norm_differential NX NH U J x (D x).
  exact: ((@norm_higher_differential_first R X (Z p) NX NH GX G P ev PN hP U J x
    (Q x)).1 (hQ x hx)).
exists H,hH,D; split; first exact: hL.
split=> // x hx v.
have [phi [hPhi _]] := @norm_higher_differential_symmetric_form_exists R 1%N X
  (Z p)
  NX NH GX G P ev PN hP U J x (Q x) (hQ x hx).
pose a := sobolev_hilbert_differential_length hH e (ev 1%N) (Q x).
have hPhiNorm : a = symmetric_form_norm hX hH (@coordinate_basisP R m) 1%N phi.
  exact: (@sobolev_hilbert_differential_lengthE R X (Z p) (P 1%N) _ _ hX hH m
    1%N e
    (@coordinate_basisP R m) (@euclidean_coordinate_orthonormal_family R m) (ev
      1%N) (Q x) phi hPhi).
have hGrouped := hGroup x (Q x) hx (hQ x hx).
change ((p+1)`!%:R*(L (p+1)%N x)^+2 = p`!%:R*(1`!%:R*a^+2)) in hGrouped.
have hFactOne : (1`!%:R : R) = 1 by rewrite factS fact0 muln1.
rewrite addn1 (factS p) natrM hFactOne mul1r [p.+1%:R * p`!%:R]mulrC -mulrA in
  hGrouped.
have hFactPos : (0 < (p`!)%:R :> R) by rewrite ltr0n fact_gt0.
have hFact := lt0r_neq0 hFactPos.
have hSquare : p.+1%:R * (L p.+1 x)^+2 = a^+2.
  apply: (mulfI hFact); exact: hGrouped.
have ha : 0 <= a := sqrtr_ge0 _.
have hL0 : 0 <= L p.+1 x := sqrtr_ge0 _.
have hValue : a = Num.sqrt (p.+1%:R : R) * L p.+1 x.
  have h := congr1 (fun y : R => Num.sqrt y) hSquare.
  rewrite (@sqrtrM R _ _ (ler0n R p.+1)) !sqrtr_sqr (ger0_norm hL0) (ger0_norm
    ha) in h.
  exact: esym h.
have hEval := symmetric_form_diagonal_norm_bound hX hH (@coordinate_basisP R m)
  phi v.
have hTuple : [ffun j => tnth [tuple v | i<1] j] = [ffun j : 'I_1 => v].
  by apply/ffunP=> j; rewrite !ffunE tnth_mktuple.
rewrite hPhi hTuple hFactOne sqrtr1 mul1r expr1 -hPhiNorm hValue mulrC in hEval.
exact: hEval.
Qed.
End EllipticJetDirectionalLengthBound.

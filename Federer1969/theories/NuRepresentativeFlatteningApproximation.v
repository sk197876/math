(** Federer (1969), 4.2.26, p. 430. Use the ordinary approximation
    theorem of 4.2.20 on an integral current close in mass to a
    rectifiable current to find its almost flattened image. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormDiffeomorphismUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  SmoothCompactSet LipschitzUP LipschitzBasic FlatCurrentsUP
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentSliceFlatLength
  CurrentFiniteMassTriangle NormalCurrentsUP ScalarRectangleBoxDensity
  IntegralCurrentClassesUP IntegralCurrentInclusions PolyhedralCurrentUnion
  IntegralCurrentUnionInclusions RectifiableCurrentBasic
  RectifiableCurrentAlgebra RectifiableCurrentApproximationUP
  RectifiableImageIntegral TopologicalGroupUP
  CurrentFlatLipschitzPushforwardSealed FlatChainsModNuPushforward
  IntegralApproximationStatement IntegralApproximationTheorem
  NormalTopCoefficient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRepresentativeFlatteningApproximation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hU := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hU m).
Local Notation massBase := (@CurrentMass.value R h2 n m setT hU).
Local Notation massN := (@current_normal_mass R h2 n setT hU m).
Local Notation Lip f L := (@is_metric_lipschitz_bound R XT XT setT f L).
Local Notation Loc f := (@is_locally_metric_lipschitz R XT XT setT f).
Local Notation hImage := (fun (_ : X) (_ : True) => Logic.I).
Local Notation Push f hf :=
  (@CurrentFlatLipschitzPushforward.value R h2 n n m setT setT hU hU
    f hImage hf).

(** Source for [nu_representative_flattening_approximation]:
    the 4.2.20 application in Federer 4.2.26, p. 430. The
    error in approximating the rectifiable image by a polyhedral
    current tends to zero with the 4.2.20 tolerance. *)
Lemma nu_representative_flattening_approximation
    (T : C) (hT : @is_flat_current R h2 n m setT hU T) (e : R) :
  @is_rectifiable_current R h2 n setT hU m T -> 0 < e ->
  exists (P : C) (f g : X -> X) (hf : Loc f),
    [ /\ @is_integral_polyhedral_current R h2 n m setT hU P,
      Lip f (1 + e), Lip g (1 + e),
      ((forall x, g (f x) = x) /\ (forall y, f (g y) = y)) &
      (massBase (Push f hf T hT - P)%R <=
        (((1 + e) ^+ m) * e + e)%:E)%E ].
Proof.
move=> [K hKR] he.
have [Q [hQI hTQ]] := @integral_current_mass_dense_in_rectifiable
  R h2 n setT hU K m T hKR e he.
have hQInt : @is_integral_current R h2 n setT hU m Q by exists K.
have [P [f [g hApprox]]] := @federer_4_2_20 R h2 n m hU Q e hQInt he.
have hL : 0 < 1 + e by rewrite addr_gt0.
have hLipF : Lip f (1 + e).
  split; first exact: ltW hL.
  move=> x y _ _; exact: integral_approximation_lipschitz hApprox x y.
have hLipG : Lip g (1 + e).
  split; first exact: ltW hL.
  move=> x y _ _; exact: integral_approximation_inverse_lipschitz hApprox x y.
have hf : Loc f := metric_lipschitz_is_local (ex_intro _ _ (conj hL hLipF)).
have hD := integral_approximation_diffeomorphism hApprox.
exists P, f, g, hf; split.
- exact: integral_approximation_polyhedral hApprox.
- exact: hLipF.
- exact: hLipG.
- split.
    move=> x; exact: (norm_diffeomorphism_left_inverse hD (x:=x) I).
  move=> y; exact: (norm_diffeomorphism_right_inverse hD (y:=y) I).
have hQR := integral_current_is_rectifiable_supported hQI.
have hQF : @is_flat_current R h2 n m setT hU Q.
  exists K; exact: rectifiable_current_flat_supported hQR.
have hDiffR : @is_rectifiable_current_supported_in R h2 n m setT hU K (T-Q).
  pose hSG := @rectifiable_current_subgroup R h2 n m setT hU K.
  exact: (subgroup_mul hSG hKR (subgroup_inv hSG hQR)).
have hDiffF : @is_flat_current R h2 n m setT hU (T-Q).
  exists K; exact: rectifiable_current_flat_supported hDiffR.
have hLipK : @is_metric_lipschitz_bound R XT XT
    (smooth_compact_carrier K) f (1 + e).
  split; first exact: hLipF.1.
  move=> x y _ _; exact: hLipF.2 x y I I.
have hPush := @nu_flat_push_mass R h2 n n setT setT hU hU
  f hImage hf K m (T-Q) hDiffF (1 + e) hDiffR hLipK.
rewrite (@nu_flat_push_sub R h2 n n setT setT hU hU f hImage hf
  m T Q hT hQF hDiffF) in hPush.
pose S := Push f hf T hT - Push f hf Q hQF.
pose Z := Push f hf Q hQF - P.
have hBoundS : (massBase S <= (((1 + e) ^+ m) * e)%:E)%E.
  rewrite EFinM.
  apply: le_trans hPush _; apply: lee_wpmul2l (ltW hTQ).
  by rewrite lee_fin exprn_ge0 ?ltW.
have hNorm := integral_approximation_normal_mass hApprox hImage hf hQF.
have hBoundZ : (massBase Z <= e%:E)%E.
  rewrite /Z -current_mass_negate opprB.
  exact: (le_trans (current_mass_le_normal_mass _) hNorm).
have -> : Push f hf T hT - P = S + Z.
  by rewrite /S /Z addrA subrK.
have hFinS := le_lt_trans hBoundS (ltry _).
have hFinZ := le_lt_trans hBoundZ (ltry _).
apply: (le_trans (current_finite_mass_triangle hFinS hFinZ) _).
by rewrite EFinD; exact: leeD hBoundS hBoundZ.
Qed.
End NuRepresentativeFlatteningApproximation.

(** Federer (1969), 4.2.26, pp. 424, 427 and 431.
    The actual operators on the common finite positive cuts
    preserve the comparison of the two sequences of lifts. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentSpaces
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP EuclideanClosedSupportTube
  CubicalRetraction CubicalRetractionSymmetry DeformationTheoremWeight
  DeformationTheoremAdmissible FlatChainsModNuSize
  NuDeformationCutoffIntegral NuDeformationLiftInterleave
  NuDeformationLiftCutCompatibility NuDeformationCompactImages
  NuDeformationCompactContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLiftCutOperators.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Variables nu p i : nat.
Hypotheses (hp : (p <= n)%N) (hpi : (p <= i)%N) (hi : (i <= n)%N).
Variable a : X.
Hypothesis ha : @cubical_unit_cube R n a.
Variables K CC L : Index.
Hypothesis hKC : forall x, car K x -> Int (car CC) x.
Local Notation tube A := (@euclidean_closed_support_tube R n A (2 * n%:R)).
Hypothesis hL : forall x, tube (car CC) x -> Int (car L) x.
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation intIn J :=
  (@is_integral_current_supported_in R h2 n Full hFull p J).
Local Notation rectIn m :=
  (@is_rectifiable_current_supported_in R h2 n m Full hFull L).
Local Notation Fnu J m := (@nu_flat_size R h2 n Full hFull J nu m).
Local Notation v := (@deformation_weight R n p a).
Local Notation u x := (@cubical_retraction_weight R n p (x + a)).
Local Notation hv := (@deformation_weight_admissible R n p a).
Local Notation push := (@deformation_push R h2 n p i a p).
Local Notation step := (@deformation_step R h2 n p i a p).
Local Notation repr T hT :=
  (@integral_current_normal_supported R h2 n Full hFull K p T hT).1.1.1.
Local Notation cut T hT r :=
  (@nu_deformation_superlevel_cut R h2 n v hv p T (repr T hT) r).

Variables Y Z : nat -> C p.
Hypotheses (hY : forall k, intIn K (Y k)) (hZ : forall k, intIn K (Z k)).
Hypothesis hYsum : exists b : R, forall N,
  (\sum_(k < N) Fnu K p (Y k.+1 - Y k) <= b%:E)%E.
Hypothesis hCross : exists b : R, forall N,
  (\sum_(k < N) Fnu K p (Y k - Z k) <= b%:E)%E.
Local Notation Ycut r k := (cut (Y k) (hY k) r).
Local Notation Zcut r k := (cut (Z k) (hZ k) r).

(** Source for [nu_deformation_lift_cut_operators_compare]:
    on the regular cuts of Federer 4.2.26, p. 427 the
    compact flat bounds on p. 424 apply to the cubical
    pushforward and homotopy step in the proof on p. 431. *)
Theorem nu_deformation_lift_cut_operators_compare d :
  0 < d -> exists r : R, 0 < r /\ r < d /\
    (forall k, is_normal_current (Ycut r k) /\
      is_normal_current (Zcut r k) /\
      [ /\ rectIn p (push (Ycut r k)), rectIn p (push (Zcut r k)),
        rectIn p.+1 (step (Ycut r k)) & rectIn p.+1 (step (Zcut r k)) ]) /\
    forall e : R, 0 < e -> exists N, forall k, (N <= k)%N ->
      (Fnu L p (push (Ycut r k) - push (Zcut r k)) < e%:E)%E /\
      (Fnu L p.+1 (step (Ycut r k) - step (Zcut r k)) < e%:E)%E.
Proof.
move=> hd.
have [r [J [hr [hrd [hJ [hI [hC _]]]]]]] :=
  @nu_deformation_lift_cuts_compare R h2 n nu p K CC hKC v hv
    Y Z hY hZ hYsum hCross d hd.
pose Ys k := Ycut r k.
pose Zs k := Zcut r k.
pose V := nu_deformation_interleave Ys Zs.
have hV k : intIn J (V k).
  by rewrite /V /nu_deformation_interleave; case: ifP=> _;
    [exact: (hI k./2).2 | exact: (hI k./2).1].
have hRhalf : 0 < r / 2 by rewrite divr_gt0 ?ltr0n.
have hnR : 0 < (n%:R : R) by rewrite ltr0n.
have hOne : 1 <= (n%:R : R) by rewrite ler1n.
have hInvLe : (n%:R : R)^-1 <= 1.
  by rewrite invr_le1 ?unitfE ?(gt_eqF hnR).
have hCut x : car J x -> r / 2 <= u x.
  move=> hx; have hLower := (hJ x hx).2.
  have /andP [h0 _] := federer_4_2_6_weight_bounds p (x + a).
  have hVle := ler_wpM2l h0 hInvLe.
  rewrite mulr1 in hVle.
  exact: le_trans hLower hVle.
have hJL x : tube (car J) x -> Int (car L) x.
  move=> hx; apply: hL.
  exact: (@euclidean_closed_support_tube_mono R n _ _ _ _
    (fun y hy => (hJ y hy).1) (lexx _) x hx).
have [hPush hStep] := @nu_deformation_compact_cut_operators_cauchy
  R h2 n J L nu p V hV hC hn a ha p i hp hpi hi (r/2) hRhalf hCut hJL.
have hRP T : intIn J T -> rectIn p (push T).
  move=> hT.
  exact: (@nu_deformation_compact_push_bound R h2 n hn J L
    a ha p hp (r/2) hRhalf hCut hJL i p T hpi (leqW hi) hT).1.
have hRH T : intIn J T -> rectIn p.+1 (step T).
  move=> hT.
  exact: (@nu_deformation_compact_step_bound R h2 n hn J L
    a ha p hp (r/2) hRhalf hCut hJL i p T hpi hi hT).1.
exists r; split=> //; split=> //; split.
  move=> k; have [hYk hZk] := hI k.
  split; first exact: (integral_current_normal_supported hYk).1.
  split; first exact: (integral_current_normal_supported hZk).1.
  by split; [exact: (hRP _ hYk) | exact: (hRP _ hZk) |
    exact: (hRH _ hYk) | exact: (hRH _ hZk)].
move=> e he.
have [N1 hN1] := hPush e he.
have [N2 hN2] := hStep e he.
exists (maxn N1 N2)=> k hk.
have hDouble : (k <= k.*2)%N by rewrite -addnn leq_addr.
have hk' := leq_trans hk hDouble.
have h1 := leq_trans (leq_maxl N1 N2) hk'.
have h2' := leq_trans (leq_maxr N1 N2) hk'.
have hP := hN1 _ _ h1 (leq_trans h1 (leqnSn k.*2)).
have hH := hN2 _ _ h2' (leq_trans h2' (leqnSn k.*2)).
by rewrite /V nu_deformation_interleave_even nu_deformation_interleave_odd
  /Ys /Zs in hP hH; split.
Qed.
End NuDeformationLiftCutOperators.

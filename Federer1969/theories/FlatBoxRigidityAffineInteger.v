(** Federer (1969), 4.2.3, p. 400, postscript of the third
    proposition, the endpoint [federer_4_2_3_3_integer]: "if also
    T in R_m(R^n), then r_1,...,r_mu are integers".  Federer gives
    no proof; the postscript follows from 4.1.28.  Here
    T restricted L_j(W)=r_j L_j#(E^m restricted W) is rectifiable
    ([flat_box_open_piece_rectifiable]); with an affine left inverse
    g_j of L_j, g_j#[T restricted L_j(W)]=r_j (E^m restricted W) is
    rectifiable by 4.1.24, p. 380, hence r_j is an integer
    ([flat_box_restricted_multiple_integer], by 4.1.28(5), p. 385). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  cardinality classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct AffineMaps LipschitzUP
  MetricLocalLipschitzComposition CurrentDomain CurrentSpaces CurrentBoundary
  FlatCurrentsUP
  FlatCurrentUnion CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMassSealed CurrentFiniteMassRepresentation CurrentMeasurableRestriction
  SmoothCompactSet
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzComposition
  CurrentFlatIdentityPushforward CurrentFlatLipschitzSupportAgreement
  CurrentFlatPushforwardZero IntegralCurrentClassesUP
  RectifiableCurrentPushforward
  EuclideanFundamentalCurrent EuclideanCharacteristicRestriction
  EuclideanLebesgueDimensions EuclideanOpenCoordinateBoxUP MeasureUP
  FlatBoxRigidityBox FlatBoxRigidityProduct FlatBoxRigidityAffine
  FlatBoxRigidityIntegerMultiple FlatBoxRigidityOpenPiece
  FlatBoxRigidityAffineIndependence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatBoxAffineBoxInteger.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Variables a b : Y.
Variable W : set Y.
Hypothesis hW : @is_euclidean_open_coordinate_box R m a b W.
Hypothesis hWm : measure_measurable (@euclidean_lebesgue_measure R m) W.
Local Notation Q := (@euclidean_fundamental_restricted_current R h2 m W hWm).
Let hQFlat := proj1 (@flat_box_product_space R h2 k a b W hW hWm).
Variable L : Y -> X.
Hypothesis hL : is_affine_map L.
Hypothesis hInj : injective L.
Let hLLocal := @flat_box_affine_local R m n L hL.
Let hLImage (y : Y) (_ : FullY y) : FullX (L y) := Logic.I.
Local Notation B := (flat_box_affine_box_image h2 hW hWm hL).

(** Source for [flat_box_affine_box_image_integer]: if
    r L#([a_1,b_1] x ... x [a_m,b_m]) is rectifiable, then r is an
    integer, Federer 4.2.3, p. 400, by 4.1.14, 4.1.24 and 4.1.28. *)
Theorem flat_box_affine_box_image_integer (r : R) :
  @is_rectifiable_current R h2 n FullX hFullX m (r *: B) ->
  exists z : int, r = z%:~R.
Proof.
move=> [K hK].
have [g [hg hgL]] := flat_box_affine_left_inverse hL hInj.
have hgLocal := @flat_box_affine_local R n m g hg.
pose hGImage (x : X) (_ : FullX x) : FullY (g x) := Logic.I.
pose hIdImage (y : Y) (_ : FullY y) : FullY y := Logic.I.
have hIdLocal := @flat_box_affine_local R m m (fun y => y)
  (linear_affine_map idfun).
pose hBF : @is_flat_current R h2 n m FullX hFullX B :=
  proj1 (@CurrentFlatLipschitzPushforward.laws R h2 m n m FullY FullX
    hFullY hFullX L hLImage hLLocal Q hQFlat).
have hZero := @flat_current_zero R h2 n m FullX hFullX.
pose hComb := flat_current_linear_combination r hBF hZero.
have hrBF : @is_flat_current R h2 n m FullX hFullX (r *: B).
  by move: hComb; rewrite addr0.
have hPush := @rectifiable_current_lipschitz_pushforward R h2 n m m FullX FullY
  hFullX hFullY g hGImage hgLocal K (r *: B) hrBF hK.
have hEq : @CurrentFlatLipschitzPushforward.value R h2 n m m FullX FullY
    hFullX hFullY g hGImage hgLocal (r *: B) hrBF = r *: Q.
  rewrite (current_flat_lipschitz_pushforward_congruence _ _ _ _ hComb
    (_ : r *: B = r *: B + 0)); last by rewrite addr0.
  rewrite current_flat_lipschitz_pushforward_linear.
  rewrite current_flat_lipschitz_pushforward_zero addr0.
  congr (r *: _).
  rewrite -(@current_flat_lipschitz_pushforward_composition R h2 m n m m
    FullY FullX FullY hFullY hFullX hFullY L g hLImage hGImage hLLocal
    hgLocal Q hQFlat).
  rewrite -[RHS](@current_flat_lipschitz_identity_pushforward R h2 m m
    FullY hFullY hIdImage hIdLocal Q hQFlat).
  apply: current_flat_lipschitz_support_agreement=> y _.
  exact: hgL.
rewrite hEq in hPush.
apply: (@flat_box_restricted_multiple_integer R h2 k a b W hW hWm r).
by eexists; exact: hPush.
Qed.
End FlatBoxAffineBoxInteger.

(** Source for [flat_box_sum_integer_choice]: choice of integer
    coefficients term by term in a finite sum. *)
Lemma flat_box_sum_integer_choice (R : pzRingType) (V : lmodType R) q
    (F G : 'I_q -> V) :
  (forall j, exists z : int, F j = z%:~R *: G j) ->
  exists z : 'I_q -> int, \sum_j F j = \sum_j (z j)%:~R *: G j.
Proof.
move=> h; have [z hz] := choice h.
by exists z; apply: eq_bigr=> j _; exact: hz.
Qed.

Section FlatBoxAffineIntegerMain.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n q : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n FullX).
Local Notation C j := (@current_space R h2 n FullX hFullX j).
Local Notation spt j := (@current_support R h2 n FullX hFullX j).
Local Notation bd j := (@current_boundary R h2 n j FullX hFullX).
Variables a b : Y.
Variable W : set Y.
Hypothesis hW : @is_euclidean_open_coordinate_box R m a b W.
Hypothesis hWm : measure_measurable (@euclidean_lebesgue_measure R m) W.
Variable L : 'I_q -> Y -> X.
Hypothesis hL : forall j, is_affine_map (L j).
Hypothesis hInj : forall j, injective (L j).
Local Notation ClW := (@closure YT W).
Hypothesis hDisj : forall j i, j != i -> L j @` W `&` L i @` ClW = set0.
Variable T : C m.
Hypothesis hFlat : @is_flat_current R h2 n m FullX hFullX T.
Hypothesis hMass : (@CurrentMass.value R h2 n m FullX hFullX T < +oo)%E.
Hypothesis hSupp : spt m T `<=` \bigcup_j L j @` ClW.
Hypothesis hRect : @is_rectifiable_current R h2 n FullX hFullX m T.
Let hT := @current_finite_mass_representation R h2 n m FullX hFullX T hMass.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m FullX hFullX T hT).
Local Notation restr A hA :=
  (@current_measurable_restriction R h2 n m FullX hFullX T hT A hA).

(** Source for [flat_box_affine_integer_piece]: if T is
    rectifiable, then T restricted L_j(W)=r_j L_j#([a_1,b_1] x ...
    x [a_m,b_m]) with an integer r_j, Federer 4.2.3, p. 400,
    postscript of the third proposition. *)
Lemma flat_box_affine_integer_piece j (A : set UT)
    (hA : measure_measurable mu A) :
  (forall z, A z <-> (L j @` W) (set_val z)) ->
  spt m (restr A hA) `<=` L j @` ClW ->
  spt k (bd k (restr A hA)) `<=` L j @` (ClW `\` W) ->
  exists z : int,
    restr A hA = z%:~R *: flat_box_affine_box_image h2 hW hWm (@hL j).
Proof.
move=> hAj hS hB.
have [hF hM] := flat_box_affine_restriction_flat hFlat hA.
have [r hr] := flat_box_affine_piece hW hWm (@hL j) (@hInj j) hF hM hS hB.
have hR := flat_box_open_piece_rectifiable hW hL hInj hDisj hSupp hA hAj hRect.
rewrite hr in hR.
have [z hz] := flat_box_affine_box_image_integer (@hInj j) hR.
by exists z; rewrite hr hz.
Qed.
End FlatBoxAffineIntegerMain.

(** Source for [federer_4_2_3_3_integer_exists]: Federer (1969),
    4.2.3, p. 400, postscript of the third proposition, existential
    form: under the hypotheses of [federer_4_2_3_3], if also
    T in R_m(R^n), then T=sum_j r_j L_j#([a_1,b_1] x ... x [a_m,b_m])
    with integers r_1,...,r_mu. *)
Theorem federer_4_2_3_3_integer_exists (R : realType) (h2 : (1+1:R)!=0) k n q
    (a b : R_n R k.+1) (W : set (R_n R k.+1))
    (hW : @is_euclidean_open_coordinate_box R k.+1 a b W)
    (hWm : measure_measurable (@euclidean_lebesgue_measure R k.+1) W)
    (L : 'I_q -> R_n R k.+1 -> R_n R n)
    (hL : forall j, is_affine_map (L j))
    (hInj : forall j, injective (L j))
    (hDisj : forall j i, j != i ->
      L j @` W `&` L i @` @closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R k.+1))) W = set0)
    (T : @current_space R h2 n (fun _ => True)
      (fun (x : R_n R n) (_ : True) => @norm_full_domain_interior R
        (R_n R n) (inner_norm (@euclidean_inner_productP R n)) x) k.+1)
    (hFlat : @is_flat_current R h2 n k.+1 _ _ T)
    (hMass : (@CurrentMass.value R h2 n k.+1 _ _ T < +oo)%E)
    (hSupp : @current_support R h2 n _ _ k.+1 T `<=`
      \bigcup_j L j @` @closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R k.+1))) W)
    (hBd : @current_support R h2 n _ _ k
        (@current_boundary R h2 n k _ _ T) `<=`
      \bigcup_j L j @` (@closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R k.+1))) W `\` W))
    (hRect : @is_rectifiable_current R h2 n _ _ k.+1 T) :
  exists r : 'I_q -> int,
    T = \sum_j (r j)%:~R *: flat_box_affine_box_image h2 hW hWm (hL j).
Proof.
rewrite {1}(flat_box_affine_sum hW hL hInj hDisj hFlat hMass hSupp).
apply: flat_box_sum_integer_choice=> j.
apply: (flat_box_affine_integer_piece hW hWm hL hInj hDisj hFlat hSupp hRect).
- by move=> z; rewrite /= liftK.
- exact: flat_box_affine_piece_support.
- exact: (flat_box_affine_piece_boundary hDisj hFlat hSupp hBd).
Qed.

(** Source for [federer_4_2_3_3_integer]: Federer (1969), 4.2.3,
    p. 400, postscript of the third proposition: under the hypotheses
    of [federer_4_2_3_3], if also T in R_m(R^n), then the real numbers
    r_1,...,r_mu with T=sum_j r_j L_j#([a_1,b_1] x ... x [a_m,b_m])
    are integers.  They agree with the integers of
    [federer_4_2_3_3_integer_exists] by the linear independence
    [flat_box_affine_box_image_independent]. *)
Theorem federer_4_2_3_3_integer (R : realType) (h2 : (1+1:R)!=0) k n q
    (a b : R_n R k.+1) (W : set (R_n R k.+1))
    (hW : @is_euclidean_open_coordinate_box R k.+1 a b W)
    (hWm : measure_measurable (@euclidean_lebesgue_measure R k.+1) W)
    (L : 'I_q -> R_n R k.+1 -> R_n R n)
    (hL : forall j, is_affine_map (L j))
    (hInj : forall j, injective (L j))
    (hDisj : forall j i, j != i ->
      L j @` W `&` L i @` @closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R k.+1))) W = set0)
    (T : @current_space R h2 n (fun _ => True)
      (fun (x : R_n R n) (_ : True) => @norm_full_domain_interior R
        (R_n R n) (inner_norm (@euclidean_inner_productP R n)) x) k.+1)
    (hFlat : @is_flat_current R h2 n k.+1 _ _ T)
    (hMass : (@CurrentMass.value R h2 n k.+1 _ _ T < +oo)%E)
    (hSupp : @current_support R h2 n _ _ k.+1 T `<=`
      \bigcup_j L j @` @closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R k.+1))) W)
    (hBd : @current_support R h2 n _ _ k
        (@current_boundary R h2 n k _ _ T) `<=`
      \bigcup_j L j @` (@closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R k.+1))) W `\` W))
    (hRect : @is_rectifiable_current R h2 n _ _ k.+1 T)
    (r : 'I_q -> R) :
  T = \sum_j r j *: flat_box_affine_box_image h2 hW hWm (hL j) ->
  forall j, exists z : int, r j = z%:~R.
Proof.
move=> hT j.
have [s hs] := federer_4_2_3_3_integer_exists hW hWm hL hInj hDisj hFlat hMass
  hSupp hBd hRect.
have hrs := @flat_box_affine_box_image_independent R h2 k n q a b W hW hWm
  L hL hInj hDisj r (fun i => (s i)%:~R) (etrans (esym hT) hs).
by exists (s j); rewrite hrs.
Qed.

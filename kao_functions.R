###############################################
######## Fonctions for KAO algorithms #########
###############################################

### Learning rate chosen within a grid (oracle = best experts)

kaoGrid <- function(Ft, expertMatrix, y) {
  N <- nrow(expertMatrix); 
  mdFt = median(Ft); mnFt = mean(Ft); sdFt = sd(Ft)
  etaGrid <- seq(from = .001, to = 1, by = .01)
  # cumulative regret
  cumul_regret <- apply(Ft/sdFt, 2, cumsum)
  #  a list of rho matrix
  rhoMatrixList <- lapply(etaGrid, function(e)rhoMatFunc(eta=e, cumulRegret=cumul_regret))
  # a matrix of aggregate Kalman
  AggKalmanMat <- matrix(sapply(rhoMatrixList, function(r)KalmanAgForecast(rhoMat=r,expertMat=expertMatrix)),nrow=N)
  # which eta is the best ?
  etaError <- apply(AggKalmanMat, 2, function(x)mean((x-y)^2))
  which.min(etaError) -> etaOptim_index
  # the best aggregate Kalman regarding eta
  aggregate_Kalman_best <- AggKalmanMat[,etaOptim_index]
  weight <- rhoMatrixList[[etaOptim_index]]
  print(etaGrid[etaOptim_index])
  res = list(pred=aggregate_Kalman_best, weight=weight)
  return(res)
}

### Learning rate chosen within a grid (oracle = best convex combination of experts)

kaoConvEta <- function(FtMat, expertMatrix, eta){
  Nobs = nrow(expertMatrix); Const = Nobs/100
  sdFt = sd(FtMat)
  pseudoLoss = FtMat/sdFt  # first term of the pseudo losses
  cumul_regret_maT <- apply(pseudoLoss, 2, cumsum)
  ftMAX <- max(FtMat)/Const
  # truncate function for the 2nd term of the pseudo loss
  TrunCATE <- function(x)pmin(pmax(0,x),ftMAX)
  # computing \hat{y}_1
  yhat = numeric(); yhat[1] = mean(expertMatrix[1,])
  weight = matrix(1/ncol(expertMatrix),ncol=ncol(expertMatrix),nrow=Nobs)
  # error = sum of the 2nd term of the pseudo loss
  error  = numeric()
  error <- TrunCATE((expertMatrix[1,]-yhat[1])^2)
  pseudoL.now = cumul_regret_maT[1,] - error 
  rhoFunc <- function(LR, Expert, Loss){# Loss=\sum_{s=1}^{t-1}pseudoLoss
    rhoVect=truncate1(exp(-LR*Loss)); rhoVect=rhoVect/sum(rhoVect)
    return(rhoVect)
  }
  weight[2,] = rhoFunc(LR=eta , Expert=expertMatrix[2,], Loss=pseudoL.now)
  yhat[2] = sum(weight[2,]*expertMatrix[2,])
  for (i in 3:Nobs){
    error <- error + TrunCATE((expertMatrix[i-1,]-yhat[i-1])^2)
    pseudoL.now = cumul_regret_maT[i-1,] - error
    weight[i,] = rhoFunc(LR=eta , Expert=expertMatrix[i,], Loss=pseudoL.now)
    yhat[i] = sum(weight[i,]*expertMatrix[i,])
  }
  finalRes = list(pred=yhat, weight=weight)
  return(finalRes)
}

kaoConv <- function(FtMat, expertMatrix, y) {
  etaGrid1 <- seq(from = .0001, to = 1, by = .01) # seq(from = .0001, to = 1, by = .01)
  TheoEta <- sqrt(2*log(ncol(expertMatrix))/nrow(expertMatrix))/max(FtMat)
  etaGrid2 <- unique(c(TheoEta, seq(from = .00001, to = TheoEta + 0.06, le = 60)))
  etaGrid <- etaGrid1
  # compute kao for each eta in the grid
  kaoList = lapply(etaGrid, function(e) kaoConvEta(FtMat=FtMat/sd(FtMat), expertMatrix=expertMatrix,eta=e))
  # extrate the predictions
  predMat = matrix(sapply(kaoList, function(l)l$pred),ncol=length(etaGrid))
  # select the best regarding the mse
  mse <- apply(predMat, 2, function(kal) mean((kal-y)^2))
  idx = which.min(mse); print(etaGrid[idx])
  pred = predMat[,idx]; weight = kaoList[[idx]]$weight
  res = list(pred=pred, weight=weight)
  return(res)
}

### Adaptive multiple learning rates (oracle = best convex combination of experts)

MLkao1 <- function(FtMat, expertMatrix, y) {
  Nexp = ncol(expertMatrix); Nexp.log = log(Nexp)
  Nobs = nrow(expertMatrix);Const = Nobs/100
  # scaling
  # FtMat = FtMat/maxFt; y = y/maxFtsqrt
  # expertMatrix = expertMatrix/maxFtsqrt
  # truncate function for the 2nd term of the pseudo loss
  ftMAX <- max(FtMat)/Const
  TrunCATE <- function(x)pmin(pmax(0,x),ftMAX)
  # initializations
  eta0 = 0; eta0 = rep(eta0, Nexp)
  etaMat = matrix(NA, nrow = Nobs, ncol = Nexp)
  weightMat = matrix(NA, nrow = Nobs, ncol = Nexp)
  elMat = FtMat; 
  eLMat = matrix(NA, nrow = Nobs, ncol = Nexp)
  predict = numeric()
  # 1
  weightMat[1,] = 1/Nexp
  predict[1] = mean(expertMatrix[1,])
  elMat[1,] = elMat[1,] - TrunCATE((expertMatrix[1,]-predict[1])^2)
  eLMat[1,] = elMat[1,] - c(crossprod(weightMat[1,], elMat[1,]))
  # B = 2^floor(log2(abs(eLMat[1,])))
  B = max(eLMat[1,])
  V = pmin(exp(700), eLMat[1,]^2)
  etaMat[1,] =  sqrt(Nexp.log/V)
  eL1eta0 <-  eLMat[1,]*(1+eta0*eLMat[1,])
  # 2:n
  L1 =  eL1eta0
  for(i in 2:Nobs){
    # cat(i,"\t")
    rho = etaMat[i-1,]*truncate1(exp(-etaMat[i-1,]*L1))
    rho = rho/sum(rho)
    weightMat[i,] = rho
    predict[i] = crossprod(weightMat[i,], expertMatrix[i,])
    elMat[i,] = elMat[i,] - TrunCATE((expertMatrix[i,]-predict[i])^2)
    eLMat[i,] = elMat[i,] - c(crossprod(weightMat[i,], elMat[i,]))
    # B = ifelse(B<abs(eLMat[i,]), 2*B, B)
    B = max(B, eLMat[i,])
    V = pmin(exp(700), V + eLMat[i,]^2)
    etaMat[i,] = pmin(1/(20*B), sqrt(Nexp.log)/sqrt(V))
    L1 = L1 + eLMat[i,]*(1+etaMat[i-1,]*eLMat[i,])
  }
  # scaling removing
  # predict = predict*maxFtsqrt
  res = list(predict=predict, weight=weightMat, etaMat=etaMat, eLMat=eLMat )
  return(res)
}
